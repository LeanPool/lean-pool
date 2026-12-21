/-
Copyright (c) 2026 Zhang Zhuo. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zhang Zhuo
-/
module

public import LeanPool.Kepler.Nli.Engines.AnalyticBase56.SoundCalculus

/-! # Products and compositions of analytic enclosures -/

@[expose] public section

namespace Kepler.Nli.Engines.AnalyticBase56

open OxI
open Kepler.Nli.Engines.OxCompact (CBox6 qrMid qrRad boxValidB)
open Kepler.Nli.Engines.OxCompact.Partial2
open Kepler.Nli.Engines.LpCompact
open Kepler.Nli.Engines.LpCompact.V2Sound
open Filter
open scoped Topology BigOperators

theorem aMulWith_encl {b : CBox6} {f g : (Fin 6 → ℝ) → ℝ} {A B : AJ}
    {VA VB : SI} {PA PB : FG}
    (hA : AEncl b f A) (hB : AEncl b g B)
    (hVA : ∀ x, boxMemV2 b x → siMem VA (f x))
    (hPA : ∀ i x, boxMemV2 b x → siMem (fgGet PA i) (partial1 i f x))
    (hVB : ∀ x, boxMemV2 b x → siMem VB (g x))
    (hPB : ∀ i x, boxMemV2 b x → siMem (fgGet PB i) (partial1 i g x)) :
    AEncl b (fun x => f x * g x) (aMulWith A B VA PA VB PB) where
  valid := hA.valid
  diff2 := fun x hx => (hA.diff2 x hx).mul (hB.diff2 x hx)
  v_mem := siMem_mul56K hA.v_mem hB.v_mem
  g_mem := fun i => by
    rw [partial1_mul ((hA.diff2 _ hA.mid_mem).of_le (by norm_num)) ((hB.diff2 _ hA.mid_mem).of_le
      (by norm_num)) i]
    have hga := hA.g_mem i; have hgb := hB.g_mem i
    have h := siMem_addK (siMem_mul56K hgb hA.v_mem) (siMem_mul56K hga hB.v_mem)
    rw [show partial1 i g (boxMidV2 b) * f (boxMidV2 b) + partial1 i f (boxMidV2 b) * g (boxMidV2 b)
      =
        f (boxMidV2 b) * partial1 i g (boxMidV2 b) + g (boxMidV2 b) * partial1 i f (boxMidV2 b) by
          ring] at h
    fin_cases i <;> simpa [aMulWith, fgGet] using h
  e_mem := fun i j ξ hξ => by
    rw [partial2_mul (hA.diff2 ξ hξ) (hB.diff2 ξ hξ) j i]
    have ht : ∀ (a b' : Fin 6),
        siMem (meF VA VB (fhGet A.h a b') (fhGet B.h a b') (fgGet PA a) (fgGet PA b') (fgGet PB a)
          (fgGet PB b'))
          (f ξ * partial2 b' a g ξ + partial1 a g ξ * partial1 b' f ξ +
           (g ξ * partial2 b' a f ξ + partial1 a f ξ * partial1 b' g ξ)) := fun a b' => by
      have h := siMem_addK (siMem_addK (siMem_mul56K (hB.e_mem a b' ξ hξ) (hVA ξ hξ))
                                       (siMem_mul56K (hPB a ξ hξ) (hPA b' ξ hξ)))
                           (siMem_addK (siMem_mul56K (hA.e_mem a b' ξ hξ) (hVB ξ hξ))
                                       (siMem_mul56K (hPA a ξ hξ) (hPB b' ξ hξ)))
      rw [show partial2 b' a g ξ * f ξ + partial1 a g ξ * partial1 b' f ξ +
          (partial2 b' a f ξ * g ξ + partial1 a f ξ * partial1 b' g ξ) =
          f ξ * partial2 b' a g ξ + partial1 a g ξ * partial1 b' f ξ +
          (g ξ * partial2 b' a f ξ + partial1 a f ξ * partial1 b' g ξ) by ring] at h
      exact h
    by_cases hji : j.val ≤ i.val
    · have heq : fhGet (aMulWith A B VA PA VB PB).h i j =
          meF VA VB (fhGet A.h i j) (fhGet B.h i j) (fgGet PA i) (fgGet PA j) (fgGet PB i) (fgGet PB
            j) := by
        fin_cases i <;> fin_cases j <;> (dsimp only at hji ⊢; first | (exfalso; omega) | rfl)
      rw [heq]; exact ht i j
    · have heq : fhGet (aMulWith A B VA PA VB PB).h i j =
          meF VA VB (fhGet A.h j i) (fhGet B.h j i) (fgGet PA j) (fgGet PA i) (fgGet PB j) (fgGet PB
            i) := by
        fin_cases i <;> fin_cases j <;> (dsimp only at hji ⊢; first | (exfalso; omega) | rfl)
      rw [heq]
      have h' := ht j i
      rw [partial2_comm (hB.diff2 ξ hξ) i j, partial2_comm (hA.diff2 ξ hξ) i j,
          show f ξ * partial2 j i g ξ + partial1 j g ξ * partial1 i f ξ +
               (g ξ * partial2 j i f ξ + partial1 j f ξ * partial1 i g ξ) =
               f ξ * partial2 j i g ξ + partial1 i g ξ * partial1 j f ξ +
               (g ξ * partial2 j i f ξ + partial1 i f ξ * partial1 j g ξ) by ring] at h'
      exact h'

theorem aMulWithNo3_encl {b : CBox6} {f g : (Fin 6 → ℝ) → ℝ} {A B : AJ}
    {VA VB : SI} {PA PB : FG}
    (hA : AEncl b f A) (hB : AEncl b g B)
    (hVA : ∀ x, boxMemV2 b x → siMem VA (f x))
    (hPA : ∀ i x, boxMemV2 b x → siMem (fgGet PA i) (partial1 i f x))
    (hVB : ∀ x, boxMemV2 b x → siMem VB (g x))
    (hPB : ∀ i x, boxMemV2 b x → siMem (fgGet PB i) (partial1 i g x))
    (hg3 : ∀ x, boxMemV2 b x → partial1 3 g x = 0)
    (hh3 : ∀ i, ∀ x, boxMemV2 b x → partial2 i 3 g x = 0) :
    AEncl b (fun x => f x * g x) (aMulWithNo3 A B VA PA VB PB) where
  valid := hA.valid
  diff2 := fun x hx => (hA.diff2 x hx).mul (hB.diff2 x hx)
  v_mem := siMem_mul56K hA.v_mem hB.v_mem
  g_mem := fun i => by
    rw [partial1_mul ((hA.diff2 _ hA.mid_mem).of_le (by norm_num)) ((hB.diff2 _ hA.mid_mem).of_le
      (by norm_num)) i]
    have hga := hA.g_mem i; have hgb := hB.g_mem i
    fin_cases i
    · simpa [aMulWithNo3, fgGet, mul_comm, add_comm] using
        siMem_addK (siMem_mul56K hgb hA.v_mem) (siMem_mul56K hga hB.v_mem)
    · simpa [aMulWithNo3, fgGet, mul_comm, add_comm] using
        siMem_addK (siMem_mul56K hgb hA.v_mem) (siMem_mul56K hga hB.v_mem)
    · simpa [aMulWithNo3, fgGet, mul_comm, add_comm] using
        siMem_addK (siMem_mul56K hgb hA.v_mem) (siMem_mul56K hga hB.v_mem)
    · change siMem (siMul56K A.g.g3 B.v) (f (boxMidV2 b) * partial1 3 g (boxMidV2 b) + g (boxMidV2
      b) * partial1 3 f (boxMidV2 b))
      rw [hg3 _ hA.mid_mem, mul_zero, zero_add, mul_comm]; exact siMem_mul56K hga hB.v_mem
    · simpa [aMulWithNo3, fgGet, mul_comm, add_comm] using
        siMem_addK (siMem_mul56K hgb hA.v_mem) (siMem_mul56K hga hB.v_mem)
    · simpa [aMulWithNo3, fgGet, mul_comm, add_comm] using
        siMem_addK (siMem_mul56K hgb hA.v_mem) (siMem_mul56K hga hB.v_mem)
  e_mem := fun i j ξ hξ => by
    rw [partial2_mul (hA.diff2 ξ hξ) (hB.diff2 ξ hξ) j i]
    have ht : ∀ (a b' : Fin 6),
        siMem (meF VA VB (fhGet A.h a b') (fhGet B.h a b') (fgGet PA a) (fgGet PA b') (fgGet PB a)
          (fgGet PB b'))
          (f ξ * partial2 b' a g ξ + partial1 a g ξ * partial1 b' f ξ +
           (g ξ * partial2 b' a f ξ + partial1 a f ξ * partial1 b' g ξ)) := fun a b' => by
      have h := siMem_addK (siMem_addK (siMem_mul56K (hB.e_mem a b' ξ hξ) (hVA ξ hξ))
                                       (siMem_mul56K (hPB a ξ hξ) (hPA b' ξ hξ)))
                           (siMem_addK (siMem_mul56K (hA.e_mem a b' ξ hξ) (hVB ξ hξ))
                                       (siMem_mul56K (hPA a ξ hξ) (hPB b' ξ hξ)))
      rw [show partial2 b' a g ξ * f ξ + partial1 a g ξ * partial1 b' f ξ +
          (partial2 b' a f ξ * g ξ + partial1 a f ξ * partial1 b' g ξ) =
          f ξ * partial2 b' a g ξ + partial1 a g ξ * partial1 b' f ξ +
          (g ξ * partial2 b' a f ξ + partial1 a f ξ * partial1 b' g ξ) by ring] at h
      exact h
    have hno3_ij : ∀ (a : Fin 6),
        siMem (siAddK (siMul56K (fhGet A.h 3 a) VB) (siMul56K (fgGet PA 3) (fgGet PB a)))
          (f ξ * partial2 a 3 g ξ + partial1 3 g ξ * partial1 a f ξ +
           (g ξ * partial2 a 3 f ξ + partial1 3 f ξ * partial1 a g ξ)) := fun a => by
      rw [hh3 a ξ hξ, hg3 ξ hξ]
      have h := siMem_addK (siMem_mul56K (hA.e_mem 3 a ξ hξ) (hVB ξ hξ)) (siMem_mul56K (hPA 3 ξ hξ)
        (hPB a ξ hξ))
      rw [show partial2 a 3 f ξ * g ξ + partial1 3 f ξ * partial1 a g ξ =
          f ξ * 0 + 0 * partial1 a f ξ + (g ξ * partial2 a 3 f ξ + partial1 3 f ξ * partial1 a g ξ)
            by ring] at h
      exact h
    have hno3_ji : ∀ (a : Fin 6),
        siMem (siAddK (siMul56K (fhGet A.h 3 a) VB) (siMul56K (fgGet PA 3) (fgGet PB a)))
          (f ξ * partial2 3 a g ξ + partial1 a g ξ * partial1 3 f ξ +
           (g ξ * partial2 3 a f ξ + partial1 a f ξ * partial1 3 g ξ)) := fun a => by
      rw [partial2_comm (hB.diff2 ξ hξ) 3 a, partial2_comm (hA.diff2 ξ hξ) 3 a,
          show f ξ * partial2 a 3 g ξ + partial1 a g ξ * partial1 3 f ξ +
               (g ξ * partial2 a 3 f ξ + partial1 a f ξ * partial1 3 g ξ) =
               f ξ * partial2 a 3 g ξ + partial1 3 g ξ * partial1 a f ξ +
               (g ξ * partial2 a 3 f ξ + partial1 3 f ξ * partial1 a g ξ) by ring]
      exact hno3_ij a
    have hno3_33 :
        siMem (siMul56K A.h.h33 VB)
          (f ξ * partial2 3 3 g ξ + partial1 3 g ξ * partial1 3 f ξ +
           (g ξ * partial2 3 3 f ξ + partial1 3 f ξ * partial1 3 g ξ)) := by
      rw [hh3 3 ξ hξ, hg3 ξ hξ]
      have h := siMem_mul56K (hA.e_mem 3 3 ξ hξ) (hVB ξ hξ)
      rw [show partial2 3 3 f ξ * g ξ =
          f ξ * 0 + 0 * partial1 3 f ξ + (g ξ * partial2 3 3 f ξ + partial1 3 f ξ * 0) by ring] at h
      exact h
    have hswap : ∀ (a b' : Fin 6),
        siMem (meF VA VB (fhGet A.h a b') (fhGet B.h a b') (fgGet PA a) (fgGet PA b') (fgGet PB a)
          (fgGet PB b'))
          (f ξ * partial2 a b' g ξ + partial1 b' g ξ * partial1 a f ξ +
           (g ξ * partial2 a b' f ξ + partial1 b' f ξ * partial1 a g ξ)) := fun a b' => by
      rw [partial2_comm (hB.diff2 ξ hξ) a b', partial2_comm (hA.diff2 ξ hξ) a b',
          show f ξ * partial2 b' a g ξ + partial1 b' g ξ * partial1 a f ξ +
               (g ξ * partial2 b' a f ξ + partial1 b' f ξ * partial1 a g ξ) =
               f ξ * partial2 b' a g ξ + partial1 a g ξ * partial1 b' f ξ +
               (g ξ * partial2 b' a f ξ + partial1 a f ξ * partial1 b' g ξ) by ring]
      exact ht a b'
    by_cases h3i : i = 3
    · subst h3i
      by_cases h3j : j = 3
      · subst h3j; exact hno3_33
      · have heq : fhGet (aMulWithNo3 A B VA PA VB PB).h 3 j =
            siAddK (siMul56K (fhGet A.h 3 j) VB) (siMul56K (fgGet PA 3) (fgGet PB j)) := by
          fin_cases j <;> first | exact absurd rfl h3j | rfl
        rw [heq]; exact hno3_ij j
    · by_cases h3j : j = 3
      · subst h3j
        have heq : fhGet (aMulWithNo3 A B VA PA VB PB).h i 3 =
            siAddK (siMul56K (fhGet A.h 3 i) VB) (siMul56K (fgGet PA 3) (fgGet PB i)) := by
          fin_cases i <;> first | exact absurd rfl h3i | rfl
        rw [heq]; exact hno3_ji i
      · by_cases hji : j.val ≤ i.val
        · have heq : fhGet (aMulWithNo3 A B VA PA VB PB).h i j =
              meF VA VB (fhGet A.h i j) (fhGet B.h i j) (fgGet PA i) (fgGet PA j) (fgGet PB i)
                (fgGet PB j) := by
            fin_cases i <;> fin_cases j <;>
              first | rfl | exact absurd rfl h3i | exact absurd rfl h3j | (exfalso; simp at hji)
          rw [heq]; exact ht i j
        · have heq : fhGet (aMulWithNo3 A B VA PA VB PB).h i j =
              meF VA VB (fhGet A.h j i) (fhGet B.h j i) (fgGet PA j) (fgGet PA i) (fgGet PB j)
                (fgGet PB i) := by
            fin_cases i <;> fin_cases j <;>
              first | rfl | exact absurd rfl h3i | exact absurd rfl h3j | (exfalso; simp at hji)
          rw [heq]; exact hswap j i

theorem aUnary_encl {b : CBox6} {f : (Fin 6 → ℝ) → ℝ} {u : ℝ → ℝ} {A : AJ}
    {PA : FG} {uV uFv uFb uSb : SI}
    (hA : AEncl b f A)
    (hPA : ∀ i x, boxMemV2 b x → siMem (fgGet PA i) (partial1 i f x))
    (hu : ∀ x, boxMemV2 b x → ContDiffAt ℝ 2 u (f x))
    (huV : siMem uV (u (f (boxMidV2 b))))
    (huFv : siMem uFv (deriv u (f (boxMidV2 b))))
    (huFb : ∀ x, boxMemV2 b x → siMem uFb (deriv u (f x)))
    (huSb : ∀ x, boxMemV2 b x → siMem uSb (deriv (deriv u) (f x))) :
    AEncl b (fun x => u (f x)) (aUnary A PA uV uFv uFb uSb) where
  valid := hA.valid
  diff2 := fun x hx => (hu x hx).comp x (hA.diff2 x hx)
  v_mem := huV
  g_mem := fun i => by
    have hm := hA.mid_mem
    change siMem _ (partial1 i (u ∘ f) (boxMidV2 b))
    rw [partial1_comp ((hu _ hm).of_le (by norm_num)) ((hA.diff2 _ hm).of_le (by norm_num)) i,
      mul_comm]
    have hga := hA.g_mem i
    fin_cases i <;> exact siMem_mul56K hga huFv
  e_mem := fun i j ξ hξ => by
    change siMem _ (partial2 j i (u ∘ f) ξ)
    rw [partial2_comp (hu ξ hξ) (hA.diff2 ξ hξ) j i]
    have ht : ∀ (a b' : Fin 6),
        siMem (siAddK (siMul56K (siMul56K (fgGet PA a) uSb) (fgGet PA b')) (siMul56K (fhGet A.h a
          b') uFb))
          (deriv (deriv u) (f ξ) * partial1 b' f ξ * partial1 a f ξ + deriv u (f ξ) * partial2 b' a
            f ξ) := fun a b' => by
      have h := siMem_addK (siMem_mul56K (siMem_mul56K (hPA a ξ hξ) (huSb ξ hξ)) (hPA b' ξ hξ))
                           (siMem_mul56K (hA.e_mem a b' ξ hξ) (huFb ξ hξ))
      rw [show partial1 a f ξ * deriv (deriv u) (f ξ) * partial1 b' f ξ + partial2 b' a f ξ * deriv
        u (f ξ) =
          deriv (deriv u) (f ξ) * partial1 b' f ξ * partial1 a f ξ + deriv u (f ξ) * partial2 b' a f
            ξ by ring] at h
      exact h
    by_cases hji : j.val ≤ i.val
    · have heq : fhGet (aUnary A PA uV uFv uFb uSb).h i j =
          siAddK (siMul56K (siMul56K (fgGet PA j) uSb) (fgGet PA i)) (siMul56K (fhGet A.h j i) uFb)
            := by
        fin_cases i <;> fin_cases j <;> (dsimp only at hji ⊢; first | (exfalso; omega) | rfl)
      have h' := ht j i
      rw [partial2_comm (hA.diff2 ξ hξ) i j,
          show deriv (deriv u) (f ξ) * partial1 i f ξ * partial1 j f ξ + deriv u (f ξ) * partial2 j
            i f ξ =
               deriv (deriv u) (f ξ) * partial1 j f ξ * partial1 i f ξ + deriv u (f ξ) * partial2 j
                 i f ξ by ring] at h'
      rw [heq]; exact h'
    · have heq : fhGet (aUnary A PA uV uFv uFb uSb).h i j =
          siAddK (siMul56K (siMul56K (fgGet PA i) uSb) (fgGet PA j)) (siMul56K (fhGet A.h i j) uFb)
            := by
        fin_cases i <;> fin_cases j <;> (dsimp only at hji ⊢; first | (exfalso; omega) | rfl)
      rw [heq]; exact ht i j

theorem aInvPos_encl {b : CBox6} {f : (Fin 6 → ℝ) → ℝ} {A R : AJ}
    (hA : AEncl b f A) (hok : aInvPos (mkSBox56 b) A = some R) :
    (∀ x, boxMemV2 b x → 0 < f x) ∧ AEncl b (fun x => (f x)⁻¹) R := by
  unfold aInvPos at hok; dsimp only at hok
  set VB := (aCalcVBPB (mkSBox56 b) A).1
  set PA := (aCalcVBPB (mkSBox56 b) A).2
  cases hiv : siInvPos56K A.v with
  | none => rw [hiv] at hok; cases hok
  | some iv =>
    rw [hiv] at hok
    cases hib : siInvPos56K VB with
    | none => rw [hib] at hok; cases hok
    | some ib =>
      rw [hib] at hok; injection hok with hR; subst hR
      rw [siInvPos56K_eq] at hiv hib
      have hpos : ∀ x, boxMemV2 b x → 0 < f x := fun x hx =>
        (siMem_invPos56 hib (aCalcVBPB_mem hA hx).1).1
      refine ⟨hpos, ?_⟩
      have hd1 : ∀ y : ℝ, y ≠ 0 → deriv Inv.inv y = -(y⁻¹ * y⁻¹) := fun y hy => by
        rw [(hasDerivAt_inv hy).deriv]; ring
      have hd2 : ∀ y : ℝ, y ≠ 0 → deriv (deriv Inv.inv) y = (y⁻¹ * y⁻¹) * y⁻¹ + (y⁻¹ * y⁻¹) * y⁻¹ :=
        fun y hy => by
        have hev : deriv Inv.inv =ᶠ[𝓝 y] fun z => -(z ^ 2)⁻¹ := by
          filter_upwards [isOpen_ne.mem_nhds hy] with z hz
          rw [hd1 z hz]; field_simp [hz]
        rw [hev.deriv_eq]
        have h := ((hasDerivAt_pow 2 y).inv (pow_ne_zero 2 hy)).neg
        have heq_fn : (fun z : ℝ => -(z ^ 2)⁻¹) = -((fun z : ℝ => z ^ 2)⁻¹) := rfl
        rw [heq_fn, h.deriv]; field_simp [hy]; ring
      have hm := hA.mid_mem
      have hmpos : f (boxMidV2 b) ≠ 0 := ne_of_gt (hpos _ hm)
      refine aUnary_encl hA (fun i x hx => (aCalcVBPB_mem hA hx).2 i)
        (fun x hx => contDiffAt_inv ℝ (ne_of_gt (hpos x hx)))
        (siMem_invPos56 hiv hA.v_mem).2
        (by rw [hd1 _ hmpos]; exact siMem_negK (siMem_mul56K (siMem_invPos56 hiv hA.v_mem).2
          (siMem_invPos56 hiv hA.v_mem).2))
        (fun x hx => by
          have hb := (siMem_invPos56 hib (aCalcVBPB_mem hA hx).1).2
          rw [hd1 _ (ne_of_gt (hpos x hx))]; exact siMem_negK (siMem_mul56K hb hb))
        (fun x hx => by
          have hb := (siMem_invPos56 hib (aCalcVBPB_mem hA hx).1).2
          rw [hd2 _ (ne_of_gt (hpos x hx))]
          exact siMem_dblK (siMem_mul56K (siMem_mul56K hb hb) hb))

theorem aSqrt_encl {b : CBox6} {f : (Fin 6 → ℝ) → ℝ} {p0 p1 p2 p3 : QR} {A R : AJ}
    (hA : AEncl b f A) (hok : aSqrt (mkSBox56 b) p0 p1 p2 p3 A = some R) :
    (∀ x, boxMemV2 b x → 0 < f x) ∧ AEncl b (fun x => Real.sqrt (f x)) R := by
  unfold aSqrt at hok; dsimp only at hok
  set VB := (aCalcVBPB (mkSBox56 b) A).1
  set PA := (aCalcVBPB (mkSBox56 b) A).2
  cases huV : siSqrtBr56K A.v p0 p1 with
  | none => simp only [huV] at hok; cases hok
  | some uV =>
    simp only [huV] at hok
    cases huB : siSqrtBr56K VB p2 p3 with
    | none => simp only [huB] at hok; cases hok
    | some uB =>
      simp only [huB] at hok
      cases hfv : siInvPos56K (siDblK uV) with
      | none => simp only [hfv] at hok; cases hok
      | some fv =>
        simp only [hfv] at hok
        cases hfb : siInvPos56K (siDblK uB) with
        | none => simp only [hfb] at hok; cases hok
        | some fb =>
          simp only [hfb] at hok
          cases hi2 : siInvPos56K (siDblK VB) with
          | none => simp only [hi2] at hok; cases hok
          | some i2 =>
            simp only [hi2] at hok; injection hok with hR; subst hR
            rw [siSqrtBr56K_eq] at huV huB
            rw [siInvPos56K_eq] at hfv hfb hi2
            have hpos : ∀ x, boxMemV2 b x → 0 < f x := fun x hx => by
              have h2 := (siMem_invPos56 hi2 (siMem_dblK (aCalcVBPB_mem hA hx).1)).1
              linarith
            refine ⟨hpos, ?_⟩
            have hsd1 : ∀ y : ℝ, 0 < y → deriv Real.sqrt y = (Real.sqrt y + Real.sqrt y)⁻¹ := fun y
              hy => by
              rw [(Real.hasDerivAt_sqrt (ne_of_gt hy)).deriv]; ring
            have hsd2 : ∀ y : ℝ, 0 < y → deriv (deriv Real.sqrt) y = -((Real.sqrt y + Real.sqrt y)⁻¹
              * (y + y)⁻¹) := fun y hy => by
              have hev : deriv Real.sqrt =ᶠ[𝓝 y] fun z => (Real.sqrt z + Real.sqrt z)⁻¹ := by
                filter_upwards [Ioi_mem_nhds hy] with z hz; exact hsd1 z hz
              rw [hev.deriv_eq]
              have hs := Real.hasDerivAt_sqrt (ne_of_gt hy)
              have hne : Real.sqrt y + Real.sqrt y ≠ 0 := by linarith [Real.sqrt_pos.mpr hy]
              have h := (hs.add hs).inv hne
              have heq_fn : (fun z : ℝ => (Real.sqrt z + Real.sqrt z)⁻¹) = (Real.sqrt + Real.sqrt)⁻¹
                := rfl
              rw [heq_fn, h.deriv]
              have hsq : Real.sqrt y * Real.sqrt y = y := Real.mul_self_sqrt (le_of_lt hy)
              dsimp only [Pi.add_apply]
              field_simp [hne, ne_of_gt hy, ne_of_gt (Real.sqrt_pos.mpr hy)]
              nlinarith
            have hm := hA.mid_mem
            have hsV := (siMem_sqrtBr56 huV hA.v_mem).2
            refine aUnary_encl hA (fun i x hx => (aCalcVBPB_mem hA hx).2 i)
              (fun x hx => Real.contDiffAt_sqrt (ne_of_gt (hpos x hx)))
              hsV
              (by rw [hsd1 _ (hpos _ hm)]; exact (siMem_invPos56 hfv (siMem_dblK hsV)).2)
              (fun x hx => by
                have hsB := (siMem_sqrtBr56 huB (aCalcVBPB_mem hA hx).1).2
                rw [hsd1 _ (hpos x hx)]; exact (siMem_invPos56 hfb (siMem_dblK hsB)).2)
              (fun x hx => by
                have hsB := (siMem_sqrtBr56 huB (aCalcVBPB_mem hA hx).1).2
                rw [hsd2 _ (hpos x hx)]
                exact siMem_negK (siMem_mul56K (siMem_invPos56 hfb (siMem_dblK hsB)).2
                  (siMem_invPos56 hi2 (siMem_dblK (aCalcVBPB_mem hA hx).1)).2))

theorem aAtan_encl {b : CBox6} {f : (Fin 6 → ℝ) → ℝ} {A : AJ} (hA : AEncl b f A) :
    AEncl b (fun x => Real.arctan (f x)) (aAtan (mkSBox56 b) A) := by
  unfold aAtan; dsimp only
  have h1 : ∀ y : ℝ, deriv Real.arctan y = (1 + y ^ 2)⁻¹ := fun y => by
    rw [(Real.hasDerivAt_arctan y).deriv, one_div]
  have h2 : ∀ y : ℝ, deriv (deriv Real.arctan) y = -(2 * y) / (1 + y ^ 2) ^ 2 := fun y => by
    rw [show deriv Real.arctan = fun z => (1 + z ^ 2)⁻¹ from funext h1]
    have hpos : 1 + y ^ 2 ≠ 0 := by positivity
    have hd := ((hasDerivAt_pow 2 y).const_add 1).inv hpos
    have heq_fn : (fun z : ℝ => (1 + z ^ 2)⁻¹) = (fun z : ℝ => 1 + z ^ 2)⁻¹ := rfl
    rw [heq_fn, hd.deriv]; ring
  have hcap : ∀ {VB : SI} {v : ℝ}, siMem VB v → siMem (siCapTight56 VB) (-(2 * v) / (1 + v ^ 2) ^ 2)
    := by
    intro VB v hv; convert siMem_capTight56 hv using 1; ring
  refine aUnary_encl hA (fun i x hx => (aCalcVBPB_mem hA hx).2 i)
    (fun _ _ => (Real.contDiff_arctan (n := (2 : WithTop ℕ∞))).contDiffAt)
    (by rw [siAtanValue56K_eq]; exact siMem_atanValue56 hA.v_mem)
    (by rw [siAtanFirst56K_eq, h1]; exact siMem_atanFirst56 hA.v_mem)
    (fun x hx => by rw [siAtanFirst56K_eq, h1]; exact siMem_atanFirst56 (aCalcVBPB_mem hA hx).1)
    (fun x hx => by rw [siCapTight56K_eq, h2]; exact hcap (aCalcVBPB_mem hA hx).1)

private theorem fhGet_aMulByLin1 (A : AJ) (VA : SI) (PA : FG) (k i j : Fin 6) (bv bg bVB : SI) :
    fhGet (aMulByLin1 A VA PA k.val bv bg bVB).h i j =
      let t := siMul56K (fhGet A.h i j) bVB
      if i = k ∧ j = k then siAddK t (siDblK (siMul56K bg (fgGet PA k)))
      else if i = k then siAddK t (siMul56K bg (fgGet PA j))
      else if j = k then siAddK t (siMul56K bg (fgGet PA i))
      else t := by
  have hpk : (match k.val with
      | 0 => PA.g0 | 1 => PA.g1 | 2 => PA.g2 | 3 => PA.g3 | 4 => PA.g4 | _ => PA.g5) = fgGet PA k :=
        by
    fin_cases k <;> rfl
  have hmod : ∀ m : Fin 6, (⟨m.val % 6, Nat.mod_lt m.val (by decide)⟩ : Fin 6) = m :=
    fun m => Fin.ext (Nat.mod_eq_of_lt m.isLt)
  have hcore : ∀ (a b : Fin 6),
      (let pAk := match k.val with
         | 0 => PA.g0
         | 1 => PA.g1
         | 2 => PA.g2
         | 3 => PA.g3
         | 4 => PA.g4
         | _ => PA.g5
       let t := siMul56K (fhGet A.h a b) bVB
       if (a.val == k.val && b.val == k.val) = true then siAddK t (siDblK (siMul56K bg pAk))
       else if (a.val == k.val) = true then siAddK t (siMul56K bg (fgGet PA ⟨b.val % 6, Nat.mod_lt
         b.val (by decide)⟩))
       else if (b.val == k.val) = true then siAddK t (siMul56K bg (fgGet PA ⟨a.val % 6, Nat.mod_lt
         a.val (by decide)⟩))
       else t) =
      (let t := siMul56K (fhGet A.h a b) bVB
       if a = k ∧ b = k then siAddK t (siDblK (siMul56K bg (fgGet PA k)))
       else if a = k then siAddK t (siMul56K bg (fgGet PA b))
       else if b = k then siAddK t (siMul56K bg (fgGet PA a))
       else t) := by
    intro a b; dsimp only; rw [hpk, hmod a, hmod b]
    by_cases ha : a = k <;> by_cases hb : b = k <;> simp [ha, hb, Fin.val_ne_of_ne]
  have hsym : ∀ (a b : Fin 6),
      (let t := siMul56K (fhGet A.h b a) bVB
       if b = k ∧ a = k then siAddK t (siDblK (siMul56K bg (fgGet PA k)))
       else if b = k then siAddK t (siMul56K bg (fgGet PA a))
       else if a = k then siAddK t (siMul56K bg (fgGet PA b))
       else t) =
      (let t := siMul56K (fhGet A.h a b) bVB
       if a = k ∧ b = k then siAddK t (siDblK (siMul56K bg (fgGet PA k)))
       else if a = k then siAddK t (siMul56K bg (fgGet PA b))
       else if b = k then siAddK t (siMul56K bg (fgGet PA a))
       else t) := by
    intro a b; dsimp only; rw [fhGet_comm A.h b a]
    by_cases ha : a = k <;> by_cases hb : b = k <;> simp [ha, hb]
  have hle_eq : ∀ a b : Fin 6, b.val ≤ a.val →
      fhGet (aMulByLin1 A VA PA k.val bv bg bVB).h a b =
        (let pAk := match k.val with
          | 0 => PA.g0
          | 1 => PA.g1
          | 2 => PA.g2
          | 3 => PA.g3
          | 4 => PA.g4
          | _ => PA.g5
         let t := siMul56K (fhGet A.h a b) bVB
         if (a.val == k.val && b.val == k.val) = true then siAddK t (siDblK (siMul56K bg pAk))
         else if (a.val == k.val) = true then siAddK t (siMul56K bg (fgGet PA ⟨b.val % 6, Nat.mod_lt
           b.val (by decide)⟩))
         else if (b.val == k.val) = true then siAddK t (siMul56K bg (fgGet PA ⟨a.val % 6, Nat.mod_lt
           a.val (by decide)⟩))
         else t) := by
    intro a b hle
    fin_cases a <;> fin_cases b <;> (dsimp only at hle ⊢; first | (exfalso; omega) | rfl)
  by_cases hji : j.val ≤ i.val
  · rw [hle_eq i j hji]; exact hcore i j
  · have hij : i.val ≤ j.val := Nat.le_of_not_le hji
    rw [fhGet_comm _ j i, hle_eq j i hij]; exact (hcore j i).trans (hsym i j)

theorem aMulByLin1_encl {b : CBox6} {f : (Fin 6 → ℝ) → ℝ} {A : AJ}
    {VA : SI} {PA : FG} (k : Fin 6) {c0 c1 : ℝ} {bv bg bVB : SI}
    (hA : AEncl b f A)
    (hPA : ∀ i x, boxMemV2 b x → siMem (fgGet PA i) (partial1 i f x))
    (hbv : siMem bv (c0 + c1 * boxMidV2 b k))
    (hbg : siMem bg c1)
    (hbVB : ∀ x, boxMemV2 b x → siMem bVB (c0 + c1 * x k)) :
    AEncl b (fun x => f x * (c0 + c1 * x k)) (aMulByLin1 A VA PA k.val bv bg bVB) where
  valid := hA.valid
  diff2 := fun x hx => (hA.diff2 x hx).mul (contDiffAt_const.add (contDiffAt_const.mul
    (contDiff_coord6 k).contDiffAt))
  v_mem := siMem_mul56K hA.v_mem hbv
  g_mem := fun i => by
    have hm := hA.mid_mem
    have hlin : ContDiffAt ℝ 2 (fun x : Fin 6 → ℝ => c0 + c1 * x k) (boxMidV2 b) :=
      contDiffAt_const.add (contDiffAt_const.mul (contDiff_coord6 k).contDiffAt)
    rw [partial1_mul ((hA.diff2 _ hm).of_le (by norm_num)) (hlin.of_le (by norm_num)) i]
    have hpl : partial1 i (fun x : Fin 6 → ℝ => c0 + c1 * x k) (boxMidV2 b) = if i = k then c1 else
      0 := by
      have hf : HasFDerivAt (fun x : Fin 6 → ℝ => c0 + c1 * x k) (c1 • ContinuousLinearMap.proj k)
        (boxMidV2 b) :=
        ((hasFDerivAt_const c0 _).add ((hasFDerivAt_coord6 k _).const_mul c1)).congr_fderiv (by
          ext v
          simp)
      unfold partial1; rw [hf.fderiv]; by_cases hik : i = k <;> simp [coord, hik]
    rw [hpl]
    by_cases hik : i = k
    · subst hik; have hga := hA.g_mem i
      have h := siMem_addK (siMem_mul56K hbg hA.v_mem) (siMem_mul56K hga hbv)
      have heq : f (boxMidV2 b) * c1 + (c0 + c1 * boxMidV2 b i) * partial1 i f (boxMidV2 b) =
          c1 * f (boxMidV2 b) + partial1 i f (boxMidV2 b) * (c0 + c1 * boxMidV2 b i) := by ring
      rw [ite_eq_left rfl, heq]
      fin_cases i <;> simpa [aMulByLin1, fgGet] using h
    · have hga := hA.g_mem i
      have h := siMem_mul56K hga hbv
      rw [ite_eq_right hik, mul_zero, zero_add, mul_comm]
      have hgf : fgGet (aMulByLin1 A VA PA k.val bv bg bVB).g i = siMul56K (fgGet A.g i) bv := by
        have hne : (i.val == k.val) = false := by simp [Fin.val_ne_of_ne hik]
        fin_cases i <;> simp [aMulByLin1, fgGet, hne]
      rw [hgf]; exact h
  e_mem := fun i j ξ hξ => by
    have hlin : ContDiffAt ℝ 2 (fun x : Fin 6 → ℝ => c0 + c1 * x k) ξ :=
      contDiffAt_const.add (contDiffAt_const.mul (contDiff_coord6 k).contDiffAt)
    rw [partial2_mul (hA.diff2 ξ hξ) hlin j i]
    have hpl : ∀ m y, partial1 m (fun x : Fin 6 → ℝ => c0 + c1 * x k) y = if m = k then c1 else 0 :=
      fun m y => by
      have hf : HasFDerivAt (fun x : Fin 6 → ℝ => c0 + c1 * x k) (c1 • ContinuousLinearMap.proj k) y
        :=
        ((hasFDerivAt_const c0 _).add ((hasFDerivAt_coord6 k _).const_mul c1)).congr_fderiv (by
          ext v
          simp)
      unfold partial1; rw [hf.fderiv]; by_cases hmk : m = k <;> simp [coord, hmk]
    have hpl2 : partial2 j i (fun x : Fin 6 → ℝ => c0 + c1 * x k) ξ = 0 := by
      unfold partial2; rw [show (fun y => partial1 i (fun x : Fin 6 → ℝ => c0 + c1 * x k) y) =
        fun _ => if i = k then c1 else 0 from funext (hpl i)]; simp
    rw [hpl, hpl, hpl2, mul_zero, zero_add]
    have hbt := hbVB ξ hξ
    have he := hA.e_mem i j ξ hξ
    rw [fhGet_aMulByLin1 A VA PA k i j bv bg bVB]; dsimp only
    by_cases hi : i = k <;> by_cases hj : j = k
    · subst hi; subst hj; simp only [and_self, ↓reduceIte]
      convert siMem_addK (siMem_mul56K he hbt) (siMem_dblK (siMem_mul56K hbg (hPA j ξ hξ))) using 1;
        ring
    · subst hi; simp only [hj, and_false, ↓reduceIte, mul_zero]
      convert siMem_addK (siMem_mul56K he hbt) (siMem_mul56K hbg (hPA j ξ hξ)) using 1; ring
    · subst hj; simp only [hi, false_and, ↓reduceIte, zero_mul, zero_add]
      convert siMem_addK (siMem_mul56K he hbt) (siMem_mul56K hbg (hPA i ξ hξ)) using 1; ring
    · simp only [hi, hj, and_false, ↓reduceIte, mul_zero, zero_mul, add_zero, zero_add]
      convert siMem_mul56K he hbt using 1; ring

private theorem partial1_comp_equiv (p : Fin 6 ≃ Fin 6) {f : (Fin 6 → ℝ) → ℝ} {x : Fin 6 → ℝ}
    (hf : DifferentiableAt ℝ f (fun k => x (p k))) (i : Fin 6) :
    partial1 i (fun y => f (fun k => y (p k))) x = partial1 (p.symm i) f (fun k => x (p k)) := by
  let L : (Fin 6 → ℝ) →L[ℝ] (Fin 6 → ℝ) := ContinuousLinearMap.pi fun k => ContinuousLinearMap.proj
    (p k)
  unfold partial1
  change (fderiv ℝ (f ∘ L) x) _ = _
  rw [(hf.hasFDerivAt.comp x L.hasFDerivAt).fderiv, ContinuousLinearMap.comp_apply]
  congr 1; funext k; simp only [L, ContinuousLinearMap.pi_apply, ContinuousLinearMap.proj_apply,
    coord, Pi.single_apply, Equiv.eq_symm_apply]

private theorem partial2_comp_equiv (p : Fin 6 ≃ Fin 6) {f : (Fin 6 → ℝ) → ℝ} {x : Fin 6 → ℝ}
    (hf : ContDiffAt ℝ 2 f (fun k => x (p k))) (i j : Fin 6) :
    partial2 j i (fun y => f (fun k => y (p k))) x =
      partial2 (p.symm j) (p.symm i) f (fun k => x (p k)) := by
  let L : (Fin 6 → ℝ) →L[ℝ] (Fin 6 → ℝ) := ContinuousLinearMap.pi fun k => ContinuousLinearMap.proj
    (p k)
  have hcdL : ContDiffAt ℝ 2 (fun y : Fin 6 → ℝ => fun k => y (p k)) x := L.contDiff.contDiffAt
  have hev : (fun y => partial1 i (fun z => f (fun k => z (p k))) y) =ᶠ[𝓝 x]
      (fun y => partial1 (p.symm i) f (fun k => y (p k))) := by
    have hd : ∀ᶠ z in 𝓝 (fun k => x (p k)), DifferentiableAt ℝ f z :=
      (hf.eventually (by norm_num)).mono fun z hz => hz.differentiableAt (by norm_num)
    filter_upwards [hcdL.continuousAt.eventually hd] with y hy
    exact partial1_comp_equiv p hy i
  unfold partial2; rw [hev.fderiv_eq]
  exact partial1_comp_equiv p (differentiableAt_partial1 hf (p.symm i)) j

theorem aEncl_comp_equiv (p : Fin 6 ≃ Fin 6) {b bp : CBox6} {f : (Fin 6 → ℝ) → ℝ} {A Ap : AJ}
    (hvalid : boxValidB b.lo b.hi = true)
    (hbp_lo : ∀ k, bp.lo k = b.lo (p k)) (hbp_hi : ∀ k, bp.hi k = b.hi (p k))
    (hA : AEncl bp f A)
    (hv : Ap.v = A.v)
    (hg : ∀ i, fgGet Ap.g i = fgGet A.g (p.symm i))
    (hh : ∀ i j, fhGet Ap.h i j = fhGet A.h (p.symm i) (p.symm j)) :
    AEncl b (fun x => f (fun k => x (p k))) Ap := by
  let L : (Fin 6 → ℝ) →L[ℝ] (Fin 6 → ℝ) := ContinuousLinearMap.pi fun k => ContinuousLinearMap.proj
    (p k)
  have hmem_p : ∀ x, boxMemV2 b x → boxMemV2 bp (fun k => x (p k)) := fun x hx k => by
    simp only [boxMemV2, hbp_lo, hbp_hi] at hx ⊢; exact hx (p k)
  have hmid_p : (fun k => boxMidV2 b (p k)) = boxMidV2 bp := by
    funext k; simp only [boxMidV2, qrMid, hbp_lo, hbp_hi]
  refine ⟨hvalid, fun x hx => (hA.diff2 _ (hmem_p x hx)).comp x L.contDiff.contDiffAt, ?_, ?_, ?_⟩
  · rw [hv, hmid_p]; exact hA.v_mem
  · intro i
    have hdiff : DifferentiableAt ℝ f (fun k => boxMidV2 b (p k)) := by
      rw [hmid_p]
      exact (hA.diff2 _ hA.mid_mem).differentiableAt (by norm_num)
    rw [hg i, partial1_comp_equiv p hdiff i, hmid_p]
    exact hA.g_mem (p.symm i)
  · intro i j ξ hξ
    rw [hh i j, partial2_comp_equiv p (hA.diff2 _ (hmem_p ξ hξ)) i j]
    exact hA.e_mem (p.symm i) (p.symm j) _ (hmem_p ξ hξ)

end Kepler.Nli.Engines.AnalyticBase56
