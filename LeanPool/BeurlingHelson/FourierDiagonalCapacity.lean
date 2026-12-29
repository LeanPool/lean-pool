/-
Copyright (c) 2026 John Tripodo. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: John Tripodo
-/
-- Modified by Lean Pool for its public library.

module

public import LeanPool.BeurlingHelson.FourierDiagonalCapacityCore
public import LeanPool.BeurlingHelson.FourierActualPrices
public import Mathlib.Analysis.Real.Pi.Bounds

/-! # Size bounds for diagonal capacity parameters -/

@[expose] public section
namespace FourierBank
noncomputable section
namespace FourierDiagonalCapacity
open FourierM8Exponent FourierActualPrices FourierConcreteGates FourierConcreteTerminal
open FourierSmoothSelfCharge FourierSmoothGate FourierListCompression FourierListTermination
open FourierMeasureGates FourierJointSelector
theorem diagonalDepth_bound (M : ℝ) (hM : 1 ≤ M) :
    (diagonalDepth M:ℝ)≤21*M := by
  unfold diagonalDepth
  push_cast
  have H := Nat.floor_le (show 0≤20*M by positivity)
  linarith

theorem diagonalQ0_bound (M : ℝ) (hM : 1 ≤ M) :
    (diagonalQ0 M:ℝ)≤86*M := by
  unfold diagonalQ0
  push_cast
  linarith [diagonalDepth_bound M hM]

theorem diagonalP_bound (M : ℝ) (hM : 1 ≤ M) :
    (diagonalP M:ℝ)≤1892*M^2 := by
  unfold diagonalP
  push_cast
  have h1 : (diagonalDepth M:ℝ)+1≤22*M := by linarith [diagonalDepth_bound M hM]
  have h2 := diagonalQ0_bound M hM
  have H:=mul_le_mul h1 h2 (by positivity : 0≤(diagonalQ0 M:ℝ)) (by positivity : 0≤22*M)
  nlinarith

theorem diagonalP_pos (M : ℝ) : 0<(diagonalP M:ℝ) := by
  unfold diagonalP diagonalQ0 diagonalDepth
  push_cast
  positivity

theorem levelCap_bound (M : ℝ) (hM : 1 ≤ M) : (levelCap M:ℝ)+1≤100002*M^2 := by
  have hm : 0<M:=by linarith
  have hη : M/m8eta M=100000*M^2:=by unfold m8eta; field_simp
  unfold levelCap
  push_cast
  rw [hη]
  have H := Nat.floor_le (show 0≤100000*M^2 by positivity)
  nlinarith

theorem diagonalClip_pos (M : ℝ) (hM : 1 ≤ M) : 0<diagonalClip M := by
  have hm : 0<M:=by linarith
  have hδ : 0<m8delta M:=by unfold m8delta;positivity
  have hP:=diagonalP_pos M
  unfold diagonalClip
  exact div_pos hδ (by positivity)

theorem m8delta_le_one (M : ℝ) (hM : 1 ≤ M) : m8delta M≤1 := by
  unfold m8delta
  apply (div_le_one (by positivity)).mpr
  have hpow : 1≤M^4:=one_le_pow₀ hM
  nlinarith

theorem diagonalClip_le_one (M : ℝ) (hM : 1 ≤ M) : diagonalClip M≤1 := by
  have hp : 1≤(diagonalP M:ℝ) := by
    unfold diagonalP diagonalQ0 diagonalDepth
    push_cast
    have hn : 0≤(⌊20*M⌋₊:ℝ):=by positivity
    nlinarith
  have hl : 1≤(levelCap M:ℝ)+1:=by linarith [Nat.cast_nonneg (α:=ℝ) (levelCap M)]
  unfold diagonalClip
  apply (div_le_one (by positivity)).mpr
  have H := mul_le_mul hp hl (by norm_num : (0:ℝ)≤1) (by positivity : 0≤(diagonalP M:ℝ))
  have H' := m8delta_le_one M hM
  nlinarith

theorem diagonalLambda_pos (M c : ℝ) (hM : 1 ≤ M) (hc : 0 < c) : 0<diagonalLambda M c := by
  unfold diagonalLambda
  positivity

theorem diagonal_lambda_ordinary_cap (M c : ℝ) (hM : 1 ≤ M) :
    (1+diagonalClip M)*diagonalLambda M c≤(c/M)^2 := by
  have hlambda : 0≤diagonalLambda M c:=by unfold diagonalLambda;positivity
  calc
    _ ≤ 2*diagonalLambda M c:=mul_le_mul_of_nonneg_right (by linarith [diagonalClip_le_one M hM])
        hlambda
    _ = _ := by unfold diagonalLambda;field_simp

theorem diagonal_clip_reciprocal (M : ℝ) (hM : 1 ≤ M) :
    1/diagonalClip M≤10^22*M^8 := by
  have hδ : 0<m8delta M:=by unfold m8delta;positivity
  have he := diagonalClip_pos M hM
  have hEq : 1/diagonalClip M=
      (10*(diagonalP M:ℝ)*((levelCap M:ℝ)+1))*(10^12*M^4) := by
    unfold diagonalClip m8delta
    field_simp
  rw [hEq]
  have hp:=diagonalP_bound M hM
  have hl:=levelCap_bound M hM
  have H:=mul_le_mul hp hl (by positivity : 0≤(levelCap M:ℝ)+1) (by positivity : 0≤1892*M^2)
  have H' := mul_le_mul_of_nonneg_left H (by positivity : 0≤10*(10^12*M^4))
  nlinarith [sq_nonneg (M^4)]

theorem log_small_const (n : ℕ) : Real.log (2*10^n:ℝ)≤1+9*(n:ℝ) := by
  rw [Real.log_mul (by norm_num : (2:ℝ)≠0) (by positivity),Real.log_pow]
  have h2 := Real.log_le_sub_one_of_pos (by norm_num : 0<(2:ℝ))
  have h10 := Real.log_le_sub_one_of_pos (by norm_num : 0<(10:ℝ))
  nlinarith [mul_le_mul_of_nonneg_left h10 (by positivity : (0:ℝ)≤n)]

theorem diagonal_clip_log (M : ℝ) (hM : 1 ≤ M) :
    Real.log ((1+diagonalClip M)/(diagonalClip M))≤210*Real.log (4*M) := by
  have he:=diagonalClip_pos M hM
  have he1:=diagonalClip_le_one M hM
  have H:=diagonal_clip_reciprocal M hM
  have hratio : (1+diagonalClip M)/(diagonalClip M)≤2*10^22*M^8 := by
    have H' := mul_le_mul_of_nonneg_left H (by norm_num : (0:ℝ)≤2)
    calc
      _ ≤ 2/diagonalClip M := div_le_div_of_nonneg_right (by linarith) he.le
      _ = 2*(1/diagonalClip M) := by ring
      _ ≤ _ := by nlinarith only [H']
  have hl:=Real.log_le_log (by positivity : 0<(1+diagonalClip M)/diagonalClip M) hratio
  have hconst:=log_small_const 22
  simp only [Nat.cast_ofNat] at hconst
  have hY:1≤Real.log (4*M):=(log_envelope M hM).1
  have hlogM:Real.log M≤Real.log (4*M):=Real.log_le_log (by positivity) (by linarith)
  rw [Real.log_mul (by positivity : (2*10^22:ℝ)≠0) (by positivity),Real.log_pow] at hl
  norm_num at hconst
  linarith

theorem diagonal_delta_log (M : ℝ) (hM : 1 ≤ M) :
    1-Real.log (smoothEps (m8delta M))≤120*Real.log (4*M) := by
  have hd : 0<m8delta M:=by unfold m8delta;positivity
  have hd1:=m8delta_le_one M hM
  have hr : (1+m8delta M)/m8delta M≤2*10^12*M^4:=by
    calc
      _ ≤ 2/m8delta M:=div_le_div_of_nonneg_right (by linarith) hd.le
      _ = _ := by unfold m8delta;field_simp
  have hl:=Real.log_le_log (by positivity : 0<(1+m8delta M)/m8delta M) hr
  have H : -Real.log (smoothEps (m8delta M))=Real.log ((1+m8delta M)/m8delta M):=by
    unfold smoothEps
    rw [Real.log_div hd.ne' (by positivity),Real.log_div (by positivity) hd.ne']
    ring
  rw [sub_eq_add_neg,H]
  rw [Real.log_mul (by positivity : (2*10^12:ℝ)≠0) (by positivity),Real.log_pow] at hl
  have hconst:=log_small_const 12
  norm_num at hconst
  have hY:= (log_envelope M hM).1
  have hlogM : Real.log M≤Real.log (4*M):=Real.log_le_log (by positivity) (by linarith)
  linarith

theorem stdCompressPrice_nonneg (M lam ε : ℝ) (hM : 0 < M) (hlam : 0 < lam) (he : 0 < ε) :
    0≤stdCompressPrice M lam ε := by
  have hL : 0≤Real.log ((1+ε)/ε):=Real.log_nonneg ((le_div_iff₀ he).2 (by linarith))
  unfold stdCompressPrice
  positivity

theorem stdAppendPrice_nonneg (M lam ε : ℝ) (T : ℕ) (hM : 1 ≤ M) (hlam : 0 < lam) (he : 0 < ε)
    (hT : 1 ≤ T) :
    0≤stdAppendPrice M lam ε T := by
  have hM0 : 0<M:=by linarith
  have hgap : 0<macroGap M:=by
    unfold macroGap
    have hlog:=Real.log_pos (show 1<2*M by linarith)
    positivity
  have hT1 : (1:ℝ)≤T:=by exact_mod_cast hT
  have hD : 0≤jointD M (8*(T:ℝ)):=div_nonneg (Real.log_nonneg (by linarith)) hgap.le
  unfold stdAppendPrice
  exact add_nonneg (stdCompressPrice_nonneg M lam ε hM0 hlam he) (mul_nonneg hD hM0.le)

theorem stdCompress_capacity_log (M lam ε : ℝ) (hM : 0 < M) (hlam : 0 < lam) (he : 0 < ε) :
    Real.log ((stdCompressCapacity M lam ε:ℝ)+2)≤stdCompressPrice M lam ε+22 :=
  log_capacity_ceiling _ (stdCompressPrice_nonneg M lam ε hM hlam he)

theorem stdAppend_capacity_log (M lam ε : ℝ) (T : ℕ) (hM : 1 ≤ M) (hlam : 0 < lam) (he : 0 < ε)
    (hT : 1 ≤ T) :
    Real.log ((stdAppendCapacity M lam ε T:ℝ)+2)≤stdAppendPrice M lam ε T+22 :=
  log_capacity_ceiling _ (stdAppendPrice_nonneg M lam ε T hM hlam he hT)

theorem diagonalT_pos (M c : ℝ) : 0<diagonalT M c := by
  unfold diagonalT concreteCapacity
  positivity

theorem diagonalCompressPrice_bound (M c : ℝ) (hM : 1 ≤ M) (hc : 0 < c) :
    stdCompressPrice M (diagonalLambda M c) (diagonalClip M)≤
      (6720/c^2)*M^4*Real.log (4*M) := by
  have hm : 0<M:=by linarith
  have heq : stdCompressPrice M (diagonalLambda M c) (diagonalClip M)=
      (32/c^2)*M^4*Real.log ((1+diagonalClip M)/diagonalClip M) := by
    unfold stdCompressPrice diagonalLambda
    field_simp
    ring
  rw [heq]
  have H:=mul_le_mul_of_nonneg_left (diagonal_clip_log M hM) (by positivity : 0≤(32/c^2)*M^4)
  convert H using 1; ring

theorem diagonalR_log_bound (M c : ℝ) (hM : 1 ≤ M) (hc : 0 < c) :
    Real.log ((diagonalR M c:ℝ)+2)≤(6720/c^2)*M^4*Real.log (4*M)+22 :=
  (stdCompress_capacity_log M _ _ (by linarith) (diagonalLambda_pos M c hM hc)
      (diagonalClip_pos M hM)).trans
    (add_le_add_left (diagonalCompressPrice_bound M c hM hc) _)

theorem M4Y_ge_M2 (M : ℝ) (hM : 1 ≤ M) : M^2≤M^4*Real.log (4*M) := by
  have hY:1≤Real.log (4*M):=(log_envelope M hM).1
  calc
    _ ≤ M^4 := pow_le_pow_right₀ hM (by omega)
    _ ≤ _ := by simpa using mul_le_mul_of_nonneg_left hY (show 0≤M^4 by positivity)

theorem M4Y_ge_one (M : ℝ) (hM : 1 ≤ M) : 1≤M^4*Real.log (4*M) :=
  (one_le_pow₀ hM).trans (M4Y_ge_M2 M hM)

theorem diagonalJ_log_bound (M c : ℝ) (hM : 1 ≤ M) (hc : 0 < c) :
    Real.log ((diagonalJ M c:ℝ)+1)≤(6720/c^2+100024)*M^4*Real.log (4*M) := by
  have hm : 0<M:=by linarith
  have hJ:=list_length_log (diagonalJ M c) (diagonalR M c) (levelCap M)
      (by unfold diagonalJ;rw [mul_comm])
  have hR:=diagonalR_log_bound M c hM hc
  have hL:=Real.log_le_sub_one_of_pos (show 0<(levelCap M:ℝ)+1 by positivity)
  have hL2:=levelCap_bound M hM
  have hM2:=M4Y_ge_M2 M hM
  have hM1:=M4Y_ge_one M hM
  nlinarith [mul_le_mul_of_nonneg_left hM2 (by norm_num : (0:ℝ)≤100002),
    mul_le_mul_of_nonneg_left hM1 (by norm_num : (0:ℝ)≤22)]

theorem diagonal_mesh_log (M : ℝ) (hM : 1 ≤ M) :
    Real.log ((meshN M (smoothEps (m8delta M)):ℝ)+1)≤200000*M^2*Real.log (4*M) := by
  have hm : 0<M:=by linarith
  have hd : 0<m8delta M:=by unfold m8delta;positivity
  have he:=smoothEps_pos (m8delta M) hd
  have he1:=smoothEps_le_one (m8delta M) hd
  have harg : 0≤1600*M^2*(1-Real.log (smoothEps (m8delta M))) := by
    have hh := Real.log_nonpos he.le he1
    exact mul_nonneg (by positivity) (by linarith)
  have hceil:=Nat.ceil_lt_add_one harg
  change (meshN M (smoothEps (m8delta M)):ℝ)<1600*M^2*(1-Real.log (smoothEps (m8delta M)))+1
      at hceil
  have H:=mul_le_mul_of_nonneg_left (diagonal_delta_log M hM) (by positivity : 0≤1600*M^2)
  have hY:1≤Real.log (4*M):=(log_envelope M hM).1
  have hprod : 1≤M^2*Real.log (4*M):=by
    exact (one_le_pow₀ hM).trans
        (by simpa using mul_le_mul_of_nonneg_left hY (show 0≤M^2 by positivity))
  have hlog:=Real.log_le_sub_one_of_pos (show 0<(meshN M (smoothEps (m8delta M)):ℝ)+1 by positivity)
  nlinarith [mul_le_mul_of_nonneg_left hprod (by norm_num : (0:ℝ)≤8000)]

theorem diagonalT_log_exact (M c : ℝ) :
    Real.log (8*(diagonalT M c:ℝ))=
      Real.log 16+Real.log ((diagonalQ0 M:ℝ)+1)+((diagonalQ0 M:ℝ)+1)*Real.log ((diagonalJ M c:ℝ)+1)+
      2*Real.log ((meshN M (smoothEps (m8delta M)):ℝ)+1) := by
  let J:ℝ:=diagonalJ M c
  let h:=diagonalQ0 M
  let Z:ℝ:=((meshN M (smoothEps (m8delta M)):ℝ)+1)
  have heq : 8*(diagonalT M c:ℝ)=16*(((h:ℝ)+1)*((J+1)^(h+1))*Z^2):=by
    unfold diagonalT concreteCapacity
    dsimp [J,h,Z]
    push_cast
    rw [pow_succ]
    ring
  rw [heq,Real.log_mul (by norm_num : (16:ℝ)≠0) (by positivity)]
  rw [Real.log_mul (by positivity) (by positivity),Real.log_mul (by positivity)
      (by positivity),Real.log_pow,Real.log_pow]
  push_cast
  ring

theorem diagonalT_log_bound (M c : ℝ) (hM : 1 ≤ M) :
    Real.log (8*(diagonalT M c:ℝ))≤
      15+((diagonalQ0 M:ℝ)+2)*Real.log ((diagonalJ M c:ℝ)+1)+400086*M^2*Real.log (4*M) := by
  rw [diagonalT_log_exact]
  have hQ:=diagonalQ0_bound M hM
  have hlogQ:=Real.log_le_sub_one_of_pos (show 0<(diagonalQ0 M:ℝ)+1 by positivity)
  have hj : 0≤Real.log ((diagonalJ M c:ℝ)+1):=Real.log_nonneg
      (by linarith [Nat.cast_nonneg (α:=ℝ) (diagonalJ M c)])
  have hY:1≤Real.log (4*M):=(log_envelope M hM).1
  have hx : M≤M^2*Real.log (4*M):=by
    have H : M≤M^2:=by simpa using (pow_le_pow_right₀ hM (show 1≤(2:ℕ) by omega))
    exact H.trans (by simpa using mul_le_mul_of_nonneg_left hY (show 0≤M^2 by positivity))
  have hQl : Real.log ((diagonalQ0 M:ℝ)+1)≤86*M^2*Real.log (4*M):=by
    linarith [mul_le_mul_of_nonneg_left hx (by norm_num : (0:ℝ)≤86)]
  have h16:=Real.log_le_sub_one_of_pos (by norm_num : 0<(16:ℝ))
  have hmesh:=diagonal_mesh_log M hM
  nlinarith only [h16,hQl,hmesh,hj]

theorem diagonal_macro_price_bound (M c : ℝ) (hM : 1 ≤ M) :
    jointD M (8*(diagonalT M c:ℝ))*M≤32000*Real.exp 12*M^2*Real.log (4*M)*Real.log
        (8*(diagonalT M c:ℝ)) := by
  have hm : 0<M:=by linarith
  have hlog : 0<Real.log (2*M):=Real.log_pos (by linarith)
  have H : jointD M (8*(diagonalT M c:ℝ))*M=
      32000*Real.exp 12*M^2*Real.log (2*M)*Real.log (8*(diagonalT M c:ℝ)):=by
    unfold jointD macroGap
    rw [Real.exp_neg]
    field_simp
  rw [H]
  have hL : 0≤Real.log (8*(diagonalT M c:ℝ)):=Real.log_nonneg (by
    have ht : (1:ℝ)≤(diagonalT M c:ℝ):=by exact_mod_cast diagonalT_pos M c
    linarith)
  have hMlog : Real.log (2*M)≤Real.log (4*M):=Real.log_le_log (by positivity) (by linarith)
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hMlog (by positivity)) hL

theorem diagonalN_log_bound (M c : ℝ) (hM : 1 ≤ M) (hc : 0 < c) :
    Real.log ((diagonalN M c:ℝ)+2)≤22+(6720/c^2)*M^4*Real.log (4*M)+
      32000*Real.exp 12*M^2*Real.log (4*M)*Real.log (8*(diagonalT M c:ℝ)) := by
  have hN:=stdAppend_capacity_log M (diagonalLambda M c) (diagonalClip M) (diagonalT M c)
    hM (diagonalLambda_pos M c hM hc) (diagonalClip_pos M hM) (diagonalT_pos M c)
  change Real.log ((diagonalN M c:ℝ)+2)≤_ at hN
  unfold stdAppendPrice at hN
  linarith only [hN,diagonalCompressPrice_bound M c hM hc,diagonal_macro_price_bound M c hM]

theorem diagonal_price_propagation (x y c h q j t n b a d z : ℝ)
    (hx : 1 ≤ x) (hy : 1 ≤ y) (hc : 1 ≤ c)
    (_hh0 : 0 ≤ h) (hh : h ≤ c * x)
    (_hq0 : 0 ≤ q) (hq : q ≤ c * x)
    (hj0 : 0 ≤ j) (hj : j ≤ c * x ^ 4 * y)
    (_ht0 : 0 ≤ t) (ht : t ≤ c + (q + 2) * j + c * x ^ 2 * y)
    (_hn0 : 0 ≤ n) (hn : n ≤ c + c * x ^ 4 * y + c * x ^ 2 * y * t)
    (_hb0 : 0 ≤ b) (hb : b ≤ (h + 1) * j)
    (ha0 : 0 ≤ a) (ha : a ≤ c + 2 * n + 2 * b)
    (hd : d ≤ c * x ^ 2 * y)
    (hz : z ≤ c + h * a + d) : z ≤ 21*c^4*x^8*y^2 := by
  have hx0 : 0 ≤ x := by linarith
  have hy0 : 0 ≤ y := by linarith
  have hc0 : 0 ≤ c := by linarith
  have hxp : ∀ (i k : ℕ), i≤k → x^i≤x^k := fun i k hk => pow_le_pow_right₀ hx hk
  have hcp : ∀ (i k : ℕ), i≤k → c^i≤c^k := fun i k hk => pow_le_pow_right₀ hc hk
  have hyp : ∀ (i k : ℕ), i≤k → y^i≤y^k := fun i k hk => pow_le_pow_right₀ hy hk
  have hc1x : 1 ≤ c*x := by nlinarith [mul_nonneg (sub_nonneg.mpr hc) (sub_nonneg.mpr hx)]
  have hq' : q+2 ≤ 3*c*x := by linarith
  have hh' : h+1 ≤ 2*c*x := by linarith
  have hprod : (q+2)*j ≤ 3*c*x*(c*x^4*y) := by
    gcongr
  have mono (i j k i' j' k' : ℕ) (hi : i ≤ i') (hj' : j ≤ j') (hk : k ≤ k') :
      c^i*x^j*y^k ≤ c^i'*x^j'*y^k' :=
    mul_le_mul (mul_le_mul (hcp i i' hi) (hxp j j' hj') (by positivity) (by positivity))
      (hyp k k' hk) (by positivity) (by positivity)
  have ha1 : c ≤ c^2*x^5*y := by
    simpa using mono 1 0 0 2 5 1 (by omega) (by omega) (by omega)
  have ha2 : c*x^2*y ≤ c^2*x^5*y := by
    simpa using mono 1 2 1 2 5 1 (by omega) (by omega) (by omega)
  have ht' : t ≤ 5*c^2*x^5*y := by nlinarith only [ht,hprod,ha1,ha2]
  have hnp : c*x^2*y*t ≤ c*x^2*y*(5*c^2*x^5*y) :=
    mul_le_mul_of_nonneg_left ht' (by positivity)
  have hn1 : c ≤ c^3*x^7*y^2 := by
    simpa using mono 1 0 0 3 7 2 (by omega) (by omega) (by omega)
  have hn2 : c*x^4*y ≤ c^3*x^7*y^2 := by
    simpa using mono 1 4 1 3 7 2 (by omega) (by omega) (by omega)
  have hn' : n ≤ 7*c^3*x^7*y^2 := by nlinarith only [hn,hnp,hn1,hn2]
  have hbp : (h+1)*j ≤ 2*c*x*(c*x^4*y) := by gcongr
  have hb1 : c^2*x^5*y ≤ c^3*x^7*y^2 := by
    simpa using mono 2 5 1 3 7 2 (by omega) (by omega) (by omega)
  have hb' : b ≤ 2*c^3*x^7*y^2 := by nlinarith only [hb,hbp,hb1]
  have ha' : a ≤ 19*c^3*x^7*y^2 := by linarith only [ha,hn1,hn',hb']
  have hzp : h*a ≤ c*x*(19*c^3*x^7*y^2) := by gcongr
  have hz1 : c ≤ c^4*x^8*y^2 := by
    simpa using mono 1 0 0 4 8 2 (by omega) (by omega) (by omega)
  have hz2 : c*x^2*y ≤ c^4*x^8*y^2 := by
    simpa using mono 1 2 1 4 8 2 (by omega) (by omega) (by omega)
  nlinarith only [hz,hzp,hz1,hz2,hd]

/-- The explicit constant `10^9 * (1 + 1/c^2 + exp 12 + Cedge)`. -/
def diagonalConstant (c Cedge : ℝ) : ℝ:=10^9*(1+1/c^2+Real.exp 12+Cedge)

theorem diagonalD_bound (M Cedge : ℝ) (hM : 1 ≤ M) (hc : 0 ≤ Cedge) :
    1≤diagonalD M Cedge ∧ Real.log (diagonalD M Cedge)≤(9+10320*Cedge)*M^2*Real.log (4*M) := by
  have hm : 0<M:=by linarith
  have hd : 0<m8delta M:=by unfold m8delta;positivity
  have hlog : 0≤1-Real.log (smoothEps (m8delta M)):=by
    have hh:=Real.log_nonpos (smoothEps_pos _ hd).le (smoothEps_le_one _ hd)
    linarith
  have hD1 : 1≤diagonalD M Cedge:=by
    unfold diagonalD
    have H : 0≤Cedge*(diagonalQ0 M:ℝ)*M*(1-Real.log (smoothEps (m8delta M))):=by positivity
    linarith [Real.pi_pos]
  have hQ := diagonalQ0_bound M hM
  have hL := diagonal_delta_log M hM
  have H := mul_le_mul hQ hL hlog (by positivity : 0≤86*M)
  have H' := mul_le_mul_of_nonneg_right H (show 0≤Cedge*M by positivity)
  have hY:= (log_envelope M hM).1
  have hprod : 1≤M^2*Real.log (4*M):=by
    exact (one_le_pow₀ hM).trans
        (by simpa using mul_le_mul_of_nonneg_left hY (show 0≤M^2 by positivity))
  refine ⟨hD1,?_⟩
  have hlogD := Real.log_le_sub_one_of_pos (show 0<diagonalD M Cedge by linarith)
  unfold diagonalD at hlogD ⊢
  nlinarith [Real.pi_lt_four,mul_le_mul_of_nonneg_left hprod (by norm_num : (0:ℝ)≤9)]

theorem diagonal_recursion_m8 (M c Cedge : ℝ) (hM : 1 ≤ M) (hc : 0 < c) (hCedge : 0 ≤ Cedge)
    (v : ℕ → ℝ) (hv0 : v 0 ≤ 0) (hvn : ∀ k, 0 ≤ v k)
    (hstep : ∀ k, v (k + 1) ≤ diagonalA M c * (v k + diagonalD M Cedge)) :
    Real.log (2+v (diagonalDepth M))≤
      84*(diagonalConstant c Cedge)^4*M^8*(Real.log (2*M))^2 := by
  let Y:=Real.log (4*M)
  let C:=diagonalConstant c Cedge
  let h:ℝ:=diagonalDepth M
  let q:ℝ:=diagonalQ0 M
  let j:=Real.log ((diagonalJ M c:ℝ)+1)
  let t:=Real.log (8*(diagonalT M c:ℝ))
  let n:=Real.log ((diagonalN M c:ℝ)+2)
  let b:=Real.log (diagonalB M c)
  let a:=Real.log (diagonalA M c+1)
  let d:=Real.log (diagonalD M Cedge)
  have hm : 0<M:=by linarith
  have hY : 1≤Y:=(log_envelope M hM).1
  have hC0 : 0≤1/c^2:=by positivity
  have hExp : 0<Real.exp 12:=Real.exp_pos _
  have hC : 1≤C:=by unfold C diagonalConstant;nlinarith
  have hC86 : 86≤C:=by unfold C diagonalConstant;nlinarith
  have hCj : 6720/c^2+100024≤C:=by
    rw [show 6720/c^2=6720*(1/c^2) by ring]
    unfold C diagonalConstant
    linarith only [hC0,hExp,hCedge]
  have hCt : 400086≤C:=by unfold C diagonalConstant;nlinarith
  have hCn : 6720/c^2≤C:=by linarith only [hCj]
  have hCD : 32000*Real.exp 12≤C:=by unfold C diagonalConstant;nlinarith
  have hCd : 9+10320*Cedge≤C:=by unfold C diagonalConstant;nlinarith
  have hC66 : 66≤C:=by unfold C diagonalConstant;nlinarith
  have hh : h≤C*M:=(diagonalDepth_bound M hM).trans (mul_le_mul_of_nonneg_right (by linarith) hm.le)
  have hq : q≤C*M:=(diagonalQ0_bound M hM).trans (mul_le_mul_of_nonneg_right hC86 hm.le)
  have hj0 : 0≤j:=Real.log_nonneg (by linarith [Nat.cast_nonneg (α:=ℝ) (diagonalJ M c)])
  have hj : j≤C*M^4*Y:=by
    have H:=diagonalJ_log_bound M c hM hc
    exact H.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCj (by positivity))
        (by linarith))
  have hT1 : (1:ℝ)≤(diagonalT M c:ℝ):=by exact_mod_cast diagonalT_pos M c
  have ht0 : 0≤t:=Real.log_nonneg (by linarith)
  have ht : t≤C+(q+2)*j+C*M^2*Y := by
    have H:=diagonalT_log_bound M c hM
    change t≤15+(q+2)*j+400086*M^2*Y at H
    exact H.trans (by
      have h1:=mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCt (by positivity : 0≤M^2))
          (by linarith : 0≤Y)
      linarith)
  have hn0 : 0≤n:=Real.log_nonneg (by linarith [Nat.cast_nonneg (α:=ℝ) (diagonalN M c)])
  have hn : n≤C+C*M^4*Y+C*M^2*Y*t := by
    have H:=diagonalN_log_bound M c hM hc
    change n≤22+(6720/c^2)*M^4*Y+32000*Real.exp 12*M^2*Y*t at H
    have H1:=mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCn (by positivity : 0≤M^4))
        (by linarith : 0≤Y)
    have H2:=mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hCD (by positivity : 0≤M^2)) (by linarith : 0≤Y)) ht0
    linarith
  have hB1 : 1≤diagonalB M c:=by
    unfold diagonalB
    exact one_le_pow₀ (by linarith [Nat.cast_nonneg (α:=ℝ) (diagonalJ M c)])
  have hb0 : 0≤b:=Real.log_nonneg hB1
  have hb : b≤(h+1)*j:=by
    dsimp [b,diagonalB,h,j]
    rw [Real.log_pow]
    push_cast
    rfl
  have hA0 : 0≤diagonalA M c:=by unfold diagonalA;positivity
  have ha0 : 0≤a:=Real.log_nonneg (by linarith)
  have ha : a≤C+2*n+2*b:=by
    have H:=log_recursion_factor (diagonalN M c:ℝ) (diagonalB M c) (by positivity) hB1
    change a≤66+2*n+2*b at H
    linarith
  have hD:=diagonalD_bound M Cedge hM hCedge
  have hd : d≤C*M^2*Y:=hD.2.trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCd (by positivity)) (by linarith))
  have hz : Real.log (2+v (diagonalDepth M))≤C+h*a+d:=by
    have H:=recurrence_log v (diagonalA M c) (diagonalD M Cedge) (diagonalDepth M)
      hA0 hD.1 hv0 hvn hstep
    change Real.log (2+v (diagonalDepth M))≤Real.log 3+h*a+d at H
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<3)]
  have H:=diagonal_price_propagation M Y C h q j t n b a d (Real.log (2+v (diagonalDepth M)))
    hM hY hC (by dsimp [h];positivity) hh (by dsimp [q];positivity) hq hj0 hj ht0 ht hn0 hn hb0 hb
        ha0 ha hd hz
  have hY2 : Y≤2*Real.log (2*M):=(log_envelope M hM).2
  have hYsq : Y^2≤(2*Real.log (2*M))^2 := (sq_le_sq₀ (by linarith) (by linarith)).mpr hY2
  exact H.trans (by
    have Hsq := mul_le_mul_of_nonneg_left hYsq (show 0≤21*C^4*M^8 by positivity)
    nlinarith)

theorem diagonal_clip_budget (M : ℝ) :
    (diagonalP M:ℝ)*((levelCap M:ℝ)+1)*diagonalClip M=m8delta M/10 := by
  unfold diagonalClip
  have hp : (diagonalP M:ℝ)≠0:=(diagonalP_pos M).ne'
  have hL : ((levelCap M:ℝ)+1)≠0:=by positivity
  field_simp

theorem diagonal_raw_budget (M c : ℝ) (hM : 1 ≤ M) :
    (1+(diagonalP M:ℝ)*((levelCap M:ℝ)+1)*diagonalClip M)*diagonalLambda M c≤(c/M)^2 := by
  rw [diagonal_clip_budget M]
  have hδ := m8delta_le_one M hM
  have hlam0 : 0≤diagonalLambda M c:=by unfold diagonalLambda;positivity
  calc
    _ ≤ 2*diagonalLambda M c:=mul_le_mul_of_nonneg_right (by linarith) hlam0
    _ = _ := by unfold diagonalLambda;field_simp

theorem diagonal_level_clip (M : ℝ) (ell : ℕ) (hM : 1 ≤ M) (hEll : ell < levelCap M) :
    (ell:ℝ)*diagonalClip M≤m8delta M/10 := by
  have hP : 1≤(diagonalP M:ℝ):=by
    unfold diagonalP diagonalQ0 diagonalDepth
    push_cast
    have hn : 0≤(⌊20*M⌋₊:ℝ):=by positivity
    nlinarith
  have hE : (ell:ℝ)≤(levelCap M:ℝ)+1:=by exact_mod_cast (show ell≤levelCap M+1 by omega)
  have hD := diagonalClip_pos M hM
  calc
    _ ≤ ((levelCap M:ℝ)+1)*diagonalClip M:=mul_le_mul_of_nonneg_right hE hD.le
    _ ≤ (diagonalP M:ℝ)*((levelCap M:ℝ)+1)*diagonalClip M := by
      have hL0 : 0≤(levelCap M:ℝ)+1:=by positivity
      have H:=mul_le_mul_of_nonneg_right hP hL0
      rw [one_mul] at H
      exact mul_le_mul_of_nonneg_right H hD.le
    _ = _ := diagonal_clip_budget M

end FourierDiagonalCapacity


end
end FourierBank
