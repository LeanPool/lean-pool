/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568FieldDefs
public import LeanPool.SunFourSquareCubic.A273568Transition

/-! # Supply -/

@[expose] public section

namespace Sun273568.Field
open Geo

lemma inverse {p : ℕ} (hp : p.Prime) (x : ℤ) (hx : ¬ (p : ℤ) ∣ x) :
    ∃ k : ℤ, IsCoprime (p : ℤ) k ∧ (k * x) % (p : ℤ) = 1 := by
  have hg : IsCoprime (p : ℤ) x := by
    apply Int.isCoprime_iff_gcd_eq_one.mpr
    have e := Int.gcd_dvd_left (p : ℤ) x
    rcases hp.eq_one_or_self_of_dvd _ (Int.natCast_dvd_natCast.mp e) with he|he
    · exact he
    · exfalso
      apply hx
      have h := Int.gcd_dvd_right (p : ℤ) x
      rwa [he] at h
  obtain ⟨a,k,hk⟩ := hg
  refine ⟨k,⟨a,x,by rw [mul_comm x k];exact hk⟩,?_⟩
  have e : k * x ≡ 1 [ZMOD (p : ℤ)] := by
    rw [Int.modEq_iff_dvd]
    exact ⟨a,by linear_combination -hk⟩
  have h : 1 < (p : ℤ) := by exact_mod_cast hp.one_lt
  unfold Int.ModEq at e
  rwa [Int.emod_eq_of_lt (a := 1) (by decide) h] at e

lemma trim {p : ℕ} (hp : p.Prime) (a : ℤ) : ∃ b ∈ List.range p, (b : ℤ) = a % (p : ℤ) := by
  have h : (0 : ℤ) < p := by exact_mod_cast hp.pos
  have e := Int.emod_nonneg a h.ne'
  have f := Int.emod_lt_of_pos a h
  exact ⟨(a % (p : ℤ)).toNat,List.mem_range.mpr (by omega),by omega⟩

theorem normalize {p : ℕ} (hp : p.Prime) (v : Vec) :
    ∃ k : ℤ, IsCoprime (p : ℤ) k ∧ cut p (scale k v) ∈ probes p := by
  obtain ⟨x,y,z⟩ := v
  by_cases h₁ : (p : ℤ) ∣ x
  · by_cases h₂ : (p : ℤ) ∣ y
    · by_cases h₃ : (p : ℤ) ∣ z
      · refine ⟨1,⟨0,1,by ring⟩,?_⟩
        simp only [scale,cut,one_mul,Int.emod_eq_zero_of_dvd h₁,
          Int.emod_eq_zero_of_dvd h₂,Int.emod_eq_zero_of_dvd h₃]
        exact List.mem_cons_self
      · obtain ⟨k,hk,e⟩ := inverse hp z h₃
        refine ⟨k,hk,?_⟩
        simp only [scale,cut,Int.emod_eq_zero_of_dvd (dvd_mul_of_dvd_right h₁ k),
          Int.emod_eq_zero_of_dvd (dvd_mul_of_dvd_right h₂ k),e]
        exact List.mem_cons_of_mem _ List.mem_cons_self
    · obtain ⟨k,hk,e⟩ := inverse hp y h₂
      obtain ⟨b,hb,eb⟩ := trim hp (k * z)
      refine ⟨k,hk,?_⟩
      simp only [scale,cut,Int.emod_eq_zero_of_dvd (dvd_mul_of_dvd_right h₁ k),e,← eb]
      exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_left _
        (List.mem_map.mpr ⟨b,hb,rfl⟩)))
  · obtain ⟨k,hk,e⟩ := inverse hp x h₁
    obtain ⟨b,hb,eb⟩ := trim hp (k * y)
    obtain ⟨c,hc,ec⟩ := trim hp (k * z)
    refine ⟨k,hk,?_⟩
    simp only [scale,cut,e,← eb,← ec]
    exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_right _
      (List.mem_flatMap.mpr ⟨b,hb,List.mem_map.mpr ⟨c,hc,rfl⟩⟩)))

lemma hits_eq (p k : ℤ) (v : Vec) (D : List Vec) (hk : IsCoprime p k) :
    hits p (cut p (scale k v)) D = hits p v D := by
  unfold hits
  apply List.filter_congr
  intro d _
  have e := cut_right p d (scale k v)
  rw [scale_dot] at e
  rw [show dot d (cut p (scale k v)) % p = (k * dot d v) % p from e]
  apply Bool.eq_iff_iff.mpr
  rw [beq_iff_eq,beq_iff_eq,← Int.dvd_iff_emod_eq_zero,← Int.dvd_iff_emod_eq_zero]
  exact ⟨hk.dvd_of_dvd_mul_left,fun h => dvd_mul_of_dvd_right h _⟩

/-- The available condition used in the supply argument. -/
def Available (p N : ℕ) (s : Bool) : Prop :=
  ∃ a : ℤ, (p : ℤ) ∣ (N : ℤ) + a ^ 2 ∧ (s = true → ¬ (p : ℤ) ∣ a)

theorem supply {p N : ℕ} {D : List Vec} {s : Bool} (hp : p.Prime)
    (hd : table p D = true) (v : Vec) (hv : dot v v = (N : ℤ)) (hr : Available p N s) :
    (if s then 2 else 1) ≤ (hits p v D).length ∧ (hits p v D).Nodup := by
  rw [table,Bool.and_eq_true,decide_eq_true_eq] at hd
  refine ⟨?_,hd.2.filter _⟩
  obtain ⟨a,ha,hne⟩ := hr
  obtain ⟨k,hk,ht⟩ := normalize hp v
  have pos : (0 : ℤ) < p := by exact_mod_cast hp.pos
  obtain ⟨j,hj,ej⟩ := Int.existsUnique_equiv_nat (k * a) pos
  have e := (cut_dot p (scale k v) (scale k v)).add (ej.pow 2)
  rw [dot_scale, scale_dot, hv, show k * (k * (N : ℤ)) + (k * a) ^ 2 = k ^ 2 * ((N : ℤ) + a ^ 2) by
    ring] at e
  have sq : sqTest p (cut p (scale k v)) j = true := by
    rw [sqTest,beq_iff_eq]
    exact Int.emod_eq_zero_of_dvd (Int.modEq_zero_iff_dvd.mp (e.trans
      (Int.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_right ha _))))
  have ok := List.all_eq_true.mp hd.1 _ ht
  rw [probeTest,hits_eq _ _ _ _ hk,Bool.and_eq_true] at ok
  have hm := List.mem_range.mpr (show j < p by omega)
  cases s with
  | false =>
    have h := ok.1
    rw [List.any_eq_true.mpr ⟨j,hm,sq⟩] at h
    simpa using h
  | true =>
    have h := ok.2
    have hj0 : j ≠ 0 := by
      rintro rfl
      apply hne rfl
      apply hk.dvd_of_dvd_mul_left
      exact Int.modEq_zero_iff_dvd.mp (by simpa using ej.symm)
    have htrue : (List.range p).any (fun i => i != 0 && sqTest p (cut p (scale k v)) i) = true :=
      List.any_eq_true.mpr ⟨j,hm,by simp [hj0,sq]⟩
    rw [htrue] at h
    simpa using h

end Sun273568.Field
