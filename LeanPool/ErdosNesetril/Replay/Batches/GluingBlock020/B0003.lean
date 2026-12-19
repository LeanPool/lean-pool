/-
Copyright (c) 2026 Abhishek Methuku. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abhishek Methuku
-/
/- Modified by Lean Pool contributors for the pinned Lean and Mathlib versions. -/
module
meta import LeanPool.ErdosNesetril.Replay.RowLiteral
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size5Part002
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size5Part003
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size5Part004
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size6Part004
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size6Part007
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size6Part008
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size6Part009
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size6Part010
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size6Part011
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size6Part012
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size6Part013
public import LeanPool.ErdosNesetril.Certificate.ReplayCompact.Counts6Part008
public import LeanPool.ErdosNesetril.Certificate.ReplayCompact.Counts6Part019
public import LeanPool.ErdosNesetril.Certificate.ReplayCompact.Counts7Part010
public import LeanPool.ErdosNesetril.Certificate.ReplayCompact.Counts7Part018
public import LeanPool.ErdosNesetril.Certificate.ReplayCompact.Counts7Part025
public import LeanPool.ErdosNesetril.Certificate.ReplayCompact.Counts7Part032
public import LeanPool.ErdosNesetril.Certificate.ReplayCompact.Counts7Part039
public import LeanPool.ErdosNesetril.Certificate.ReplayCompact.Counts7Part046
public import LeanPool.ErdosNesetril.Certificate.ReplayCompact.Counts7Part053
public import LeanPool.ErdosNesetril.Certificate.ReplayCompact.Counts7Part060
public import LeanPool.ErdosNesetril.Certificate.ReplayCompact.Counts7Part067
public import LeanPool.ErdosNesetril.Certificate.ReplayCompact.Counts7Part075
public import LeanPool.ErdosNesetril.Certificate.ReplayCompactTargets
public import LeanPool.ErdosNesetril.Certificate.ReplayDirectWitness
public import LeanPool.ErdosNesetril.Certificate.ReplayFastImages.Mask0044287
public import LeanPool.ErdosNesetril.Certificate.ReplayFastImages.Mask0044539
public import LeanPool.ErdosNesetril.Certificate.ReplayFastImages.Mask0048115
public import LeanPool.ErdosNesetril.Certificate.ReplayFastImages.Mask0048627
public import LeanPool.ErdosNesetril.Certificate.ReplayFastImages.Mask0048754
public import LeanPool.ErdosNesetril.Certificate.ReplayFastImages.Mask0048828
public import LeanPool.ErdosNesetril.Certificate.ReplayFastImages.Mask0058935
public import LeanPool.ErdosNesetril.Certificate.ReplayFastImages.Mask0059132
public import LeanPool.ErdosNesetril.Certificate.ReplayFastImages.Mask0061176
public import LeanPool.ErdosNesetril.Certificate.ReplayFastImages.Mask0111991
public import LeanPool.ErdosNesetril.Certificate.ReplayFastImages.Mask0113657
public import LeanPool.ErdosNesetril.Certificate.ReplayFastImages.Mask0114034
public import LeanPool.ErdosNesetril.Certificate.ReplayFastImages.Mask0120383
public import LeanPool.ErdosNesetril.Certificate.ReplayFastImages.Mask0120831
public import LeanPool.ErdosNesetril.Certificate.ReplayFastImages.Mask0259965
public import LeanPool.ErdosNesetril.Certificate.ReplayFastImages.Mask0376319
public import LeanPool.ErdosNesetril.Certificate.ReplayFastImages.Mask0380407
public import LeanPool.ErdosNesetril.Certificate.ReplayFastTargetImages
public import LeanPool.ErdosNesetril.Certificate.ReplayMaskMoves
public import LeanPool.ErdosNesetril.Certificate.ReplayMin.Minimum5
public import LeanPool.ErdosNesetril.Certificate.ReplayMin.Minimum6
public import LeanPool.ErdosNesetril.Certificate.ReplayMin.Minimum7
public import LeanPool.ErdosNesetril.Certificate.ReplayObjectiveWitness
public import LeanPool.ErdosNesetril.Certificate.ReplayPreparedTargets
public import LeanPool.ErdosNesetril.Certificate.ReplayTargetKeys.Mask0042234
public import LeanPool.ErdosNesetril.Certificate.ReplayTargetKeys.Mask0044470
public import LeanPool.ErdosNesetril.Certificate.ReplayTargetKeys.Mask0044536
public import LeanPool.ErdosNesetril.Certificate.ReplayTargetKeys.Mask0048565
public import LeanPool.ErdosNesetril.Certificate.ReplayTargetKeys.Mask0111981
public import LeanPool.ErdosNesetril.Certificate.ReplayTargetKeys.Mask0114040
public import LeanPool.ErdosNesetril.Certificate.ReplayTargetKeys.Mask0120570
public import LeanPool.ErdosNesetril.Replay.RowMoves000325.P000
public import LeanPool.ErdosNesetril.Replay.RowMoves000325.P004
public import LeanPool.ErdosNesetril.Replay.RowMoves000325.P006
public import LeanPool.ErdosNesetril.Replay.RowCheck000325
meta import LeanPool.ErdosNesetril.Replay.KernelRfl
public import LeanPool.ErdosNesetril.Certificate.ReplayGluingRows.Block004.Flags
public import LeanPool.ErdosNesetril.Certificate.ReplayGluingMaskMoves
public import LeanPool.ErdosNesetril.Certificate.ReplayFinSlices
public import LeanPool.ErdosNesetril.Replay.Keys.P004
public import LeanPool.ErdosNesetril.Replay.Keys.P005
public import LeanPool.ErdosNesetril.Replay.Keys.P006
public import LeanPool.ErdosNesetril.Replay.Keys.P007
public import LeanPool.ErdosNesetril.Replay.Keys.P011
public import LeanPool.ErdosNesetril.Replay.Keys.P013
public import LeanPool.ErdosNesetril.Replay.Keys.P014
public import LeanPool.ErdosNesetril.Replay.Keys.P015
public import LeanPool.ErdosNesetril.Replay.Keys.P016
public import LeanPool.ErdosNesetril.Replay.Keys.P017
public import LeanPool.ErdosNesetril.Replay.Keys.P019
public import LeanPool.ErdosNesetril.Replay.Keys.P020
public import LeanPool.ErdosNesetril.Replay.Keys.P022
public import LeanPool.ErdosNesetril.Replay.Keys.P023
public import LeanPool.ErdosNesetril.Replay.Keys.P024
public import LeanPool.ErdosNesetril.Replay.Keys.P025
public import LeanPool.ErdosNesetril.Replay.Keys.P030
public import LeanPool.ErdosNesetril.Replay.Keys.P031
public import LeanPool.ErdosNesetril.Replay.Keys.P033
public import LeanPool.ErdosNesetril.Replay.Keys.P034
public import LeanPool.ErdosNesetril.Replay.Keys.P036
public import LeanPool.ErdosNesetril.Replay.Keys.P037
public import LeanPool.ErdosNesetril.Replay.Keys.P038
public import LeanPool.ErdosNesetril.Replay.Keys.P039
public import LeanPool.ErdosNesetril.Replay.Keys.P040
public import LeanPool.ErdosNesetril.Replay.Keys.P042
public import LeanPool.ErdosNesetril.Replay.Keys.P044
public import LeanPool.ErdosNesetril.Replay.Keys.P045
public import LeanPool.ErdosNesetril.Replay.Keys.P046
public import LeanPool.ErdosNesetril.Replay.Keys.P048
public import LeanPool.ErdosNesetril.Replay.Keys.P051
public import LeanPool.ErdosNesetril.Replay.Keys.P052
public import LeanPool.ErdosNesetril.Replay.Keys.P053
public import LeanPool.ErdosNesetril.Replay.Keys.P054
public import LeanPool.ErdosNesetril.Replay.Keys.P055
public import LeanPool.ErdosNesetril.Replay.Keys.P057
public import LeanPool.ErdosNesetril.Replay.Keys.P059
public import LeanPool.ErdosNesetril.Replay.Keys.P061
public import LeanPool.ErdosNesetril.Replay.Keys.P064
public import LeanPool.ErdosNesetril.Replay.Keys.P065
public import LeanPool.ErdosNesetril.Replay.Keys.P066
public import LeanPool.ErdosNesetril.Replay.Keys.P067
public import LeanPool.ErdosNesetril.Replay.Keys.P068
public import LeanPool.ErdosNesetril.Replay.Keys.P071
public import LeanPool.ErdosNesetril.Replay.Keys.P073
public import LeanPool.ErdosNesetril.Replay.Keys.P074
public import LeanPool.ErdosNesetril.Replay.Keys.P009
public import LeanPool.ErdosNesetril.Replay.Keys.P021
public import LeanPool.ErdosNesetril.Replay.Keys.P027
public import LeanPool.ErdosNesetril.Replay.Keys.P029
public import LeanPool.ErdosNesetril.Replay.Keys.P035
public import LeanPool.ErdosNesetril.Replay.Keys.P043
public import LeanPool.ErdosNesetril.Replay.Keys.P049
public import LeanPool.ErdosNesetril.Certificate.ReplayFastImages.Mask0384699
public import LeanPool.ErdosNesetril.Replay.Keys.P047
public import LeanPool.ErdosNesetril.Replay.Keys.P072
public import LeanPool.ErdosNesetril.Replay.Keys.P075

/-! Check a batch of rooted flag data and its contribution to the gluing sum. -/

@[expose] public section

/- ENReplay.Batches.GluingBlock020.B0003 -/
section
noncomputable section

section
namespace EN.Certificate.ReplayGluingRows.Block020.Rows032From000

open EN.Certificate.ReplayGluingRows.Block020



/-- The pattern keys and flag relabelings for row 036 starting at column 000. -/
noncomputable def Row036From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v17742 v23501 v22748 v32155 v22748 v32155 v31406 v40954 v2\
    1566 v43743 v23276 v43857 v23276 v43857 v31768 v45122;v07106 v09815 v11958 v13069;v17734 v2350\
    2 v22715 v32156 v22715 v32156 v31381 v40956 v21560 v43738 v23247 v43846 v23247 v43846 v31737 v\
    45117;v07113 v09808 v11993 v13035;v17743 v23503 v22736 v32157 v22749 v32158 v31397 v40955 v215\
    67 v43744 v23265 v43855 v23277 v43858 v31759 v45111;v07120 v09829 v12000 v13090;v17744 v23504 \
    v22741 v32159 v22750 v32160 v31402 v40960 v21568 v43745 v23270 v43859 v23278 v43861 v31764 v45\
    123;v17739 v23505 v22730 v32164 v22723 v32161 v31390 v40959 v21564 v43734 v23260 v43852 v2325\
    4 v43838 v31747 v45125;v06338 v12520 v09159 v13007;v16933 v22181 v24886 v28533 v18865 v25875 v\
    34940 v37261 v19535 v32174 v29122 v40961 v20945 v33137 v35903 v42071;v06233 v12526 v09116 v129\
    75;v16937 v22185 v24890 v28540 v18868 v25881 v34943 v37269 v19509 v32180 v29087 v40967 v20935 \
    v33143 v35891 v42079;v06352 v12527 v09165 v12911;v16935 v22182 v24889 v28534 v18866 v25866 v34\
    941 v37251 v19537 v32166 v29123 v40963 v20946 v33128 v35904 v42065;v16936 v22184 v24887 v2853\
    6 v18867 v25877 v34935 v37263 v19536 v32175 v29111 v40962 v20947 v33138 v35899 v42072;v06275 v\
    12537 v09123 v12864;v16938 v22187 v24892 v28542 v18869 v25878 v34944 v37267 v19517 v32178 v291\
    04 v40968 v20936 v33141 v35892 v42078;v19453 v23666 v27813 v33336 v26624 v32642 v39179 v41186 \
    v23262 v43854 v31753 v45108 v31001 v43959 v39937 v45781;v19438 v23667 v27817 v33337 v26600 v32\
    643 v39130 v41188 v23244 v43844 v31734 v45110 v30979 v43950 v39899 v45783;v19456 v23668 v2782\
    0 v33338 v26629 v32645 v39164 v41187 v23265 v43855 v31756 v45109 v31007 v43961 v39928 v45775;v\
    19455 v23667 v27816 v33337 v26626 v32646 v39180 v41190 v23264 v43844 v31755 v45110 v31003 v439\
    35 v39938 v45785;v19454 v23668 v27814 v33338 v26627 v32648 v39157 v41194 v23263 v43855 v31749 \
    v45109 v31002 v43963 v39921 v45790"

/-- The serialization and relabeling witnesses for row 036 from column 000. -/
noncomputable def Row036From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v17742/m2265 v23501/m2275 v22748/m2289 v32155/m2296 v22748\
    /m2305 v32155/m2313 v31406/m2321 v40954/m2330 v21566/m2338 v43743/m2350 v23276/m2364 v43857/m2\
    372 v23276/m2385 v43857/m2395 v31768/m2404 v45122/m2416;v07106/m2228 v09815/m2234 v11958/m224\
    7 v13069/m2258;v17734/m2265 v23502/m2275 v22715/m2289 v32156/m2296 v22715/m2305 v32156/m2313 v\
    31381/m2321 v40956/m2330 v21560/m2338 v43738/m2350 v23247/m2364 v43846/m2373 v23247/m2385 v438\
    46/m2396 v31737/m2404 v45117/m2416;v07113/m2229 v09808/m2234 v11993/m2248 v13035/m2258;v17743/\
    m2266 v23503/m2276 v22736/m2289 v32157/m2296 v22749/m2305 v32158/m2313 v31397/m2322 v40955/m23\
    30 v21567/m2339 v43744/m2351 v23265/m2364 v43855/m2372 v23277/m2385 v43858/m2395 v31759/m2405 \
    v45111/m2417;v07120/m2229 v09829/m2234 v12000/m2248 v13090/m2258;v17744/m2266 v23504/m2276 v22\
    741/m2289 v32159/m2296 v22750/m2305 v32160/m2313 v31402/m2322 v40960/m2330 v21568/m2339 v43745\
    /m2351 v23270/m2364 v43859/m2373 v23278/m2385 v43861/m2395 v31764/m2405 v45123/m2418;v17739/m2\
    267 v23505/m2277 v22730/m2289 v32164/m2296 v22723/m2305 v32161/m2313 v31390/m2322 v40959/m233\
    0 v21564/m2340 v43734/m2352 v23260/m2364 v43852/m2373 v23254/m2385 v43838/m2395 v31747/m2405 v\
    45125/m2417;v06338/m2232 v12520/m2240 v09159/m2253 v13007/m2261;v16933/m2270 v22181/m2281 v248\
    86/m2292 v28533/m2299 v18865/m2307 v25875/m2315 v34940/m2324 v37261/m2332 v19535/m2344 v32174/\
    m2357 v29122/m2366 v40961/m2376 v20945/m2388 v33137/m2399 v35903/m2408 v42071/m2420;v06233/m22\
    32 v12526/m2240 v09116/m2253 v12975/m2261;v16937/m2270 v22185/m2281 v24890/m2292 v28540/m2299 \
    v18868/m2307 v25881/m2315 v34943/m2324 v37269/m2332 v19509/m2344 v32180/m2357 v29087/m2366 v40\
    967/m2376 v20935/m2388 v33143/m2399 v35891/m2408 v42079/m2420;v06352/m2232 v12527/m2241 v09165\
    /m2253 v12911/m2261;v16935/m2270 v22182/m2281 v24889/m2292 v28534/m2299 v18866/m2307 v25866/m2\
    315 v34941/m2324 v37251/m2332 v19537/m2344 v32166/m2357 v29123/m2366 v40963/m2376 v20946/m238\
    8 v33128/m2399 v35904/m2408 v42065/m2420;v16936/m2270 v22184/m2281 v24887/m2292 v28536/m2299 v\
    18867/m2307 v25877/m2315 v34935/m2324 v37263/m2332 v19536/m2344 v32175/m2357 v29111/m2366 v409\
    62/m2377 v20947/m2388 v33138/m2399 v35899/m2408 v42072/m2421;v06275/m2232 v12537/m2242 v09123/\
    m2255 v12864/m2261;v16938/m2270 v22187/m2281 v24892/m2292 v28542/m2299 v18869/m2307 v25878/m23\
    15 v34944/m2324 v37267/m2332 v19517/m2344 v32178/m2357 v29104/m2366 v40968/m2376 v20936/m2389 \
    v33141/m2399 v35892/m2409 v42078/m2420;v19453/m2272 v23666/m2285 v27813/m2294 v33336/m2302 v26\
    624/m2311 v32642/m2318 v39179/m2327 v41186/m2335 v23262/m2346 v43854/m2361 v31753/m2368 v45108\
    /m2381 v31001/m2391 v43959/m2402 v39937/m2412 v45781/m2424;v19438/m2272 v23667/m2283 v27817/m2\
    294 v33337/m2301 v26600/m2311 v32643/m2318 v39130/m2327 v41188/m2335 v23244/m2346 v43844/m236\
    1 v31734/m2368 v45110/m2379 v30979/m2391 v43950/m2402 v39899/m2412 v45783/m2424;v19456/m2273 v\
    23668/m2284 v27820/m2294 v33338/m2301 v26629/m2311 v32645/m2318 v39164/m2327 v41187/m2335 v232\
    65/m2347 v43855/m2360 v31756/m2368 v45109/m2379 v31007/m2391 v43961/m2402 v39928/m2412 v45775/\
    m2424;v19455/m2272 v23667/m2285 v27816/m2294 v33337/m2302 v26626/m2311 v32646/m2318 v39180/m23\
    27 v41190/m2335 v23264/m2346 v43844/m2359 v31755/m2368 v45110/m2381 v31003/m2391 v43935/m2402 \
    v39938/m2412 v45785/m2424;v19454/m2273 v23668/m2286 v27814/m2294 v33338/m2302 v26627/m2311 v32\
    648/m2318 v39157/m2327 v41194/m2335 v23263/m2347 v43855/m2362 v31749/m2368 v45109/m2381 v31002\
    /m2391 v43963/m2402 v39921/m2412 v45790/m2425"

/-- The block column at an offset from column 000 in row 036. -/
noncomputable def Row036From000Column (j : Fin 58) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- Check the stored gluing witness at an offset in row 036 from column 000. -/
def Row036From000Test (j : Fin 58) : Bool :=
    treeMaskGluingCellOK block root (blockIndex 36) (Row036From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row036From000Witnesses[j.val]?.getD []) (Row036From000[j.val]?.getD ([], [])).1

/-- The replay condition for the selected cell in row 036 from column 000. -/
abbrev Row036From000Claim (j : Fin 58) : Prop := Row036From000Test j = true

theorem Row036From000Tail : ∀ j : Fin 22, Row036From000Claim (indexAfter (n := 58) 36 j) := by
  exact RowCheck000325.sound (fun j : Fin 22 => Row036From000Test (indexAfter (n := 58) 36 j))
    (by checked_rfl)

theorem Row036From000Check : ∀ j : Fin 58, 36 ≤ j.val + 0 → Row036From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 36) Row036From000Tail j hupper


theorem Row036From000OK (j : Fin 58) (hupper : 36 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 36).val] = some F ∧
      decodeFlag root block.flags[(Row036From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row036From000[j.val]?.getD ([], [])).1 :=
  treeMaskGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row036From000Check j hupper)



/-- The pattern keys and flag relabelings for row 037 starting at column 000. -/
noncomputable def Row037From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v01622 v02363;v07132 v09906 v11947 v13106;v01559 v02\
      310;v07139 v09913 v11958 v13069;v01638 v02374;v07146 v09927 v11964 v13122;v07152 v09941 \
      v11952 v13116;v02577 v03133;v05522 v08373 v09894 v11037;v02632 v03222;v05648 v08467 v100\
      34 v11069;v02671 v03183;v05564 v08387 v09936 v11044;v05627 v08433 v09971 v11062;v02708 v\
      03238;v05662 v08474 v10041 v11074;v07633 v10427 v13042 v13847;v07650 v10532 v13106 v1393\
      4;v07657 v10539 v13069 v13902;v07663 v10546 v13112 v13940;v07668 v10560 v13080 v13959"

/-- The serialization and relabeling witnesses for row 037 from column 000. -/
noncomputable def Row037From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v01622/m128 v02363/m161;v07132/m2064 v09906/m2077 v1\
      1947/m2086 v13106/m2103;v01559/m129 v02310/m164;v07139/m2065 v09913/m2077 v11958/m2089 v\
      13069/m2104;v01638/m129 v02374/m162;v07146/m2065 v09927/m2077 v11964/m2087 v13122/m2103;\
      v07152/m2064 v09941/m2077 v11952/m2086 v13116/m2103;v02577/m145 v03133/m181;v05522/m206\
      9 v08373/m2079 v09894/m2094 v11037/m2107;v02632/m145 v03222/m182;v05648/m2069 v08467/m20\
      79 v10034/m2094 v11069/m2107;v02671/m145 v03183/m183;v05564/m2069 v08387/m2080 v09936/m2\
      094 v11044/m2109;v05627/m2069 v08433/m2079 v09971/m2094 v11062/m2107;v02708/m145 v03238/\
      m182;v05662/m2069 v08474/m2079 v10041/m2094 v11074/m2107;v07633/m2071 v10427/m2083 v1304\
      2/m2096 v13847/m2112;v07650/m2071 v10532/m2083 v13106/m2096 v13934/m2112;v07657/m2072 v1\
      0539/m2083 v13069/m2097 v13902/m2112;v07663/m2071 v10546/m2083 v13112/m2096 v13940/m2112\
      \x3bv07668/m2072 v10560/m2083 v13080/m2099 v13959/m2112"

/-- The block column at an offset from column 000 in row 037. -/
noncomputable def Row037From000Column (j : Fin 58) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- Check the stored gluing witness at an offset in row 037 from column 000. -/
def Row037From000Test (j : Fin 58) : Bool :=
    treeMaskGluingCellOK block root (blockIndex 37) (Row037From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row037From000Witnesses[j.val]?.getD []) (Row037From000[j.val]?.getD ([], [])).1

/-- The replay condition for the selected cell in row 037 from column 000. -/
abbrev Row037From000Claim (j : Fin 58) : Prop := Row037From000Test j = true

theorem Row037From000Tail : ∀ j : Fin 21, Row037From000Claim (indexAfter (n := 58) 37 j) := by
  exact RowCheck000325.sound (fun j : Fin 21 => Row037From000Test (indexAfter (n := 58) 37 j))
    (by checked_rfl)

theorem Row037From000Check : ∀ j : Fin 58, 37 ≤ j.val + 0 → Row037From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 37) Row037From000Tail j hupper


theorem Row037From000OK (j : Fin 58) (hupper : 37 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 37).val] = some F ∧
      decodeFlag root block.flags[(Row037From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row037From000[j.val]?.getD ([], [])).1 :=
  treeMaskGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row037From000Check j hupper)

end EN.Certificate.ReplayGluingRows.Block020.Rows032From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block020.Rows032From000

open EN.Certificate.ReplayGluingRows.Block020



/-- The pattern keys and flag relabelings for row 038 starting at column 000. -/
noncomputable def Row038From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v17732 v23507 v22709 v32165 v22709 v32165 v31376 v40971 \
    v21558 v43736 v23241 v43840 v23241 v43840 v31731 v45116;v07139 v09864 v11958 v13042;v17735 v23\
    508 v22712 v32166 v22716 v32167 v31378 v40963 v21560 v43738 v23244 v43844 v23247 v43846 v3173\
    4 v45110;v07146 v09920 v11964 v13080;v17736 v23509 v22713 v32168 v22717 v32169 v31379 v40975 v\
    21561 v43739 v23245 v43845 v23248 v43847 v31735 v45119;v17733 v23510 v22711 v32173 v22710 v321\
    70 v31377 v40974 v21559 v43731 v23243 v43841 v23242 v43835 v31732 v45121;v06233 v12526 v09116 \
    v12975;v16937 v22185 v24890 v28540 v18868 v25881 v34943 v37269 v19509 v32180 v29087 v40967 v20\
    935 v33143 v35891 v42079;v06212 v12548 v09092 v12962;v16959 v22211 v24916 v28582 v18877 v2591\
    4 v34952 v37313 v19505 v32207 v29082 v40980 v20931 v33158 v35887 v42087;v06247 v12558 v09123 v\
    12897;v16950 v22193 v24911 v28549 v18869 v25872 v34944 v37259 v19511 v32172 v29088 v40973 v209\
    36 v33135 v35892 v42070;v16955 v22206 v24898 v28564 v18874 v25896 v34937 v37286 v19510 v32187 \
    v29085 v40965 v20937 v33149 v35890 v42077;v06219 v12525 v09097 v12851;v16960 v22213 v24918 v28\
    584 v18878 v25902 v34953 v37308 v19506 v32202 v29084 v40981 v20932 v33153 v35888 v42084;v1943\
    8 v23667 v27817 v33337 v26600 v32643 v39130 v41188 v23244 v43844 v31734 v45110 v30979 v43950 v\
    39899 v45783;v19435 v23671 v27847 v33343 v26597 v32653 v39123 v41209 v23241 v43840 v31731 v451\
    16 v30975 v43948 v39892 v45793;v19441 v23672 v27850 v33344 v26605 v32655 v39127 v41199 v23247 \
    v43846 v31734 v45110 v30982 v43951 v39896 v45776;v19440 v23673 v27841 v33346 v26602 v32656 v39\
    131 v41211 v23246 v43842 v31736 v45118 v30981 v43933 v39900 v45795;v19439 v23674 v27826 v3334\
    7 v26603 v32658 v39126 v41215 v23245 v43845 v31733 v45112 v30980 v43953 v39895 v45788"

/-- The serialization and relabeling witnesses for row 038 from column 000. -/
noncomputable def Row038From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v17732/m2265 v23507/m2275 v22709/m2289 v32165/m2296 v227\
    09/m2305 v32165/m2313 v31376/m2321 v40971/m2330 v21558/m2338 v43736/m2350 v23241/m2364 v43840/\
    m2373 v23241/m2385 v43840/m2396 v31731/m2404 v45116/m2416;v07139/m2229 v09864/m2234 v11958/m22\
    49 v13042/m2258;v17735/m2266 v23508/m2276 v22712/m2289 v32166/m2296 v22716/m2305 v32167/m2313 \
    v31378/m2322 v40963/m2330 v21560/m2341 v43738/m2353 v23244/m2364 v43844/m2373 v23247/m2386 v43\
    846/m2397 v31734/m2405 v45110/m2417;v07146/m2229 v09920/m2234 v11964/m2248 v13080/m2259;v17736\
    /m2266 v23509/m2276 v22713/m2289 v32168/m2296 v22717/m2305 v32169/m2313 v31379/m2322 v40975/m2\
    330 v21561/m2339 v43739/m2351 v23245/m2364 v43845/m2373 v23248/m2385 v43847/m2396 v31735/m240\
    5 v45119/m2417;v17733/m2267 v23510/m2277 v22711/m2289 v32173/m2296 v22710/m2305 v32170/m2313 v\
    31377/m2322 v40974/m2330 v21559/m2340 v43731/m2352 v23243/m2364 v43841/m2373 v23242/m2385 v438\
    35/m2396 v31732/m2405 v45121/m2417;v06233/m2232 v12526/m2240 v09116/m2253 v12975/m2261;v16937/\
    m2270 v22185/m2281 v24890/m2292 v28540/m2299 v18868/m2307 v25881/m2315 v34943/m2324 v37269/m23\
    32 v19509/m2344 v32180/m2357 v29087/m2366 v40967/m2376 v20935/m2388 v33143/m2399 v35891/m2408 \
    v42079/m2420;v06212/m2232 v12548/m2243 v09092/m2254 v12962/m2262;v16959/m2270 v22211/m2281 v24\
    916/m2292 v28582/m2299 v18877/m2307 v25914/m2315 v34952/m2324 v37313/m2332 v19505/m2344 v32207\
    /m2357 v29082/m2366 v40980/m2377 v20931/m2388 v33158/m2399 v35887/m2408 v42087/m2421;v06247/m2\
    232 v12558/m2242 v09123/m2253 v12897/m2261;v16950/m2270 v22193/m2281 v24911/m2292 v28549/m229\
    9 v18869/m2308 v25872/m2315 v34944/m2325 v37259/m2332 v19511/m2344 v32172/m2357 v29088/m2366 v\
    40973/m2377 v20936/m2388 v33135/m2399 v35892/m2408 v42070/m2421;v16955/m2270 v22206/m2281 v248\
    98/m2292 v28564/m2299 v18874/m2307 v25896/m2315 v34937/m2324 v37286/m2332 v19510/m2344 v32187/\
    m2357 v29085/m2366 v40965/m2377 v20937/m2388 v33149/m2399 v35890/m2408 v42077/m2421;v06219/m22\
    32 v12525/m2243 v09097/m2254 v12851/m2262;v16960/m2270 v22213/m2281 v24918/m2292 v28584/m2299 \
    v18878/m2307 v25902/m2315 v34953/m2324 v37308/m2332 v19506/m2344 v32202/m2357 v29084/m2366 v40\
    981/m2377 v20932/m2388 v33153/m2399 v35888/m2408 v42084/m2421;v19438/m2272 v23667/m2283 v27817\
    /m2294 v33337/m2301 v26600/m2311 v32643/m2318 v39130/m2327 v41188/m2335 v23244/m2346 v43844/m2\
    361 v31734/m2368 v45110/m2379 v30979/m2391 v43950/m2402 v39899/m2412 v45783/m2424;v19435/m227\
    2 v23671/m2283 v27847/m2294 v33343/m2301 v26597/m2311 v32653/m2318 v39123/m2327 v41209/m2335 v\
    23241/m2346 v43840/m2361 v31731/m2368 v45116/m2379 v30975/m2391 v43948/m2402 v39892/m2412 v457\
    93/m2424;v19441/m2273 v23672/m2284 v27850/m2294 v33344/m2301 v26605/m2311 v32655/m2318 v39127/\
    m2327 v41199/m2335 v23247/m2347 v43846/m2362 v31734/m2369 v45110/m2380 v30982/m2391 v43951/m24\
    02 v39896/m2412 v45776/m2424;v19440/m2272 v23673/m2285 v27841/m2294 v33346/m2302 v26602/m2311 \
    v32656/m2318 v39131/m2327 v41211/m2335 v23246/m2346 v43842/m2361 v31736/m2368 v45118/m2381 v30\
    981/m2391 v43933/m2402 v39900/m2412 v45795/m2424;v19439/m2273 v23674/m2284 v27826/m2294 v33347\
    /m2301 v26603/m2311 v32658/m2318 v39126/m2327 v41215/m2335 v23245/m2347 v43845/m2362 v31733/m2\
    368 v45112/m2382 v30980/m2391 v43953/m2402 v39895/m2412 v45788/m2425"

/-- The block column at an offset from column 000 in row 038. -/
noncomputable def Row038From000Column (j : Fin 58) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- Check the stored gluing witness at an offset in row 038 from column 000. -/
def Row038From000Test (j : Fin 58) : Bool :=
    treeMaskGluingCellOK block root (blockIndex 38) (Row038From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row038From000Witnesses[j.val]?.getD []) (Row038From000[j.val]?.getD ([], [])).1

/-- The replay condition for the selected cell in row 038 from column 000. -/
abbrev Row038From000Claim (j : Fin 58) : Prop := Row038From000Test j = true

theorem Row038From000Tail : ∀ j : Fin 20, Row038From000Claim (indexAfter (n := 58) 38 j) := by
  exact RowCheck000325.sound (fun j : Fin 20 => Row038From000Test (indexAfter (n := 58) 38 j))
    (by checked_rfl)

theorem Row038From000Check : ∀ j : Fin 58, 38 ≤ j.val + 0 → Row038From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 38) Row038From000Tail j hupper


theorem Row038From000OK (j : Fin 58) (hupper : 38 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 38).val] = some F ∧
      decodeFlag root block.flags[(Row038From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row038From000[j.val]?.getD ([], [])).1 :=
  treeMaskGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row038From000Check j hupper)



/-- The pattern keys and flag relabelings for row 039 starting at column 000. -/
noncomputable def Row039From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v01543 v02294;v07165 v09871 v11993 v13035;v01601 v\
      02347;v07179 v09885 v12006 v13052;v07186 v09899 v11975 v13048;v02598 v03114;v05529 v0836\
      6 v09880 v11019;v02653 v03130;v05655 v08447 v09999 v11037;v02693 v03167;v05571 v08380 v0\
      9922 v11024;v05634 v08426 v09957 v11030;v02763 v03180;v05676 v08460 v10006 v11044;v0764\
      0 v10420 v13035 v13834;v07657 v10483 v13069 v13847;v07687 v10490 v13063 v13840;v07669 v1\
      0497 v13076 v13861;v07698 v10511 v13095 v13889"

/-- The serialization and relabeling witnesses for row 039 from column 000. -/
noncomputable def Row039From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v01543/m128 v02294/m165;v07165/m2064 v09871/m2077 \
      v11993/m2090 v13035/m2104;v01601/m128 v02347/m163;v07179/m2064 v09885/m2077 v12006/m208\
      8 v13052/m2103;v07186/m2064 v09899/m2077 v11975/m2088 v13048/m2103;v02598/m145 v03114/m1\
      82;v05529/m2069 v08366/m2079 v09880/m2094 v11019/m2107;v02653/m145 v03130/m182;v05655/m2\
      069 v08447/m2079 v09999/m2094 v11037/m2108;v02693/m146 v03167/m182;v05571/m2069 v08380/m\
      2080 v09922/m2094 v11024/m2109;v05634/m2069 v08426/m2079 v09957/m2094 v11030/m2108;v0276\
      3/m145 v03180/m182;v05676/m2069 v08460/m2079 v10006/m2094 v11044/m2108;v07640/m2071 v104\
      20/m2083 v13035/m2096 v13834/m2112;v07657/m2071 v10483/m2083 v13069/m2096 v13847/m2113;v\
      07687/m2071 v10490/m2083 v13063/m2096 v13840/m2113;v07669/m2073 v10497/m2083 v13076/m209\
      6 v13861/m2113;v07698/m2071 v10511/m2083 v13095/m2096 v13889/m2113"

/-- The block column at an offset from column 000 in row 039. -/
noncomputable def Row039From000Column (j : Fin 58) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- Check the stored gluing witness at an offset in row 039 from column 000. -/
def Row039From000Test (j : Fin 58) : Bool :=
    treeMaskGluingCellOK block root (blockIndex 39) (Row039From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row039From000Witnesses[j.val]?.getD []) (Row039From000[j.val]?.getD ([], [])).1

/-- The replay condition for the selected cell in row 039 from column 000. -/
abbrev Row039From000Claim (j : Fin 58) : Prop := Row039From000Test j = true

theorem Row039From000Tail : ∀ j : Fin 19, Row039From000Claim (indexAfter (n := 58) 39 j) := by
  exact RowCheck000325.sound (fun j : Fin 19 => Row039From000Test (indexAfter (n := 58) 39 j))
    (by checked_rfl)

theorem Row039From000Check : ∀ j : Fin 58, 39 ≤ j.val + 0 → Row039From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 39) Row039From000Tail j hupper


theorem Row039From000OK (j : Fin 58) (hupper : 39 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 39).val] = some F ∧
      decodeFlag root block.flags[(Row039From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row039From000[j.val]?.getD ([], [])).1 :=
  treeMaskGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row039From000Check j hupper)

end EN.Certificate.ReplayGluingRows.Block020.Rows032From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block020.Rows040From000

open EN.Certificate.ReplayGluingRows.Block020



/-- The pattern keys and flag relabelings for row 040 starting at column 000. -/
noncomputable def Row040From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v17746 v23513 v22737 v32175 v22737 v32175 v31394 v4096\
    2 v21567 v43744 v23265 v43855 v23265 v43855 v31756 v45109;v07179 v09955 v12006 v13095;v17748 v\
    23515 v22742 v32183 v22738 v32177 v31395 v40970 v21569 v43746 v23271 v43860 v23266 v43856 v317\
    57 v45113;v17740 v23516 v22731 v32188 v22720 v32178 v31387 v40968 v21564 v43734 v23260 v43852 \
    v23251 v43837 v31744 v45115;v06359 v12533 v09171 v13013;v16940 v22186 v24893 v28541 v18871 v25\
    883 v34945 v37270 v19538 v32176 v29126 v40969 v20948 v33139 v35905 v42073;v06254 v12554 v0911\
    5 v12974;v16962 v22212 v24919 v28583 v18880 v25916 v34954 v37314 v19512 v32193 v29091 v40985 v\
    20935 v33143 v35891 v42079;v06394 v12565 v09176 v12918;v16953 v22194 v24914 v28550 v18872 v258\
    74 v34946 v37260 v19545 v32168 v29130 v40975 v20949 v33131 v35906 v42067;v16958 v22207 v24901 \
    v28565 v18876 v25898 v34938 v37287 v19542 v32183 v29115 v40970 v20950 v33140 v35901 v42074;v06\
    296 v12541 v09122 v12863;v16965 v22217 v24926 v28586 v18881 v25904 v34955 v37309 v19520 v3219\
    1 v29108 v40989 v20936 v33141 v35892 v42078;v19456 v23668 v27821 v33339 v26628 v32644 v39181 v\
    41189 v23265 v43855 v31759 v45111 v31004 v43960 v39939 v45782;v19441 v23672 v27851 v33345 v266\
    04 v32654 v39132 v41210 v23247 v43846 v31737 v45117 v30979 v43950 v39899 v45783;v19465 v23679 \
    v27863 v33354 v26647 v32664 v39166 v41200 v23277 v43858 v31759 v45111 v31007 v43961 v39928 v45\
    775;v19463 v23674 v27845 v33348 v26639 v32665 v39184 v41220 v23274 v43845 v31767 v45119 v3100\
    6 v43936 v39940 v45786;v19461 v23681 v27830 v33356 v26643 v32667 v39159 v41224 v23271 v43860 v\
    31752 v45113 v31005 v43964 v39923 v45791"

/-- The serialization and relabeling witnesses for row 040 from column 000. -/
noncomputable def Row040From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v17746/m2265 v23513/m2275 v22737/m2289 v32175/m2296 v2\
    2737/m2305 v32175/m2313 v31394/m2321 v40962/m2330 v21567/m2464 v43744/m2473 v23265/m2479 v4385\
    5/m2483 v23265/m2386 v43855/m2494 v31756/m2404 v45109/m2416;v07179/m2228 v09955/m2234 v12006/m\
    2431 v13095/m2434;v17748/m2265 v23515/m2275 v22742/m2289 v32183/m2296 v22738/m2305 v32177/m231\
    3 v31395/m2321 v40970/m2459 v21569/m2462 v43746/m2471 v23271/m2364 v43860/m2373 v23266/m2385 v\
    43856/m2396 v31757/m2404 v45113/m2505;v17740/m2267 v23516/m2277 v22731/m2289 v32188/m2296 v227\
    20/m2305 v32178/m2313 v31387/m2322 v40968/m2459 v21564/m2463 v43734/m2472 v23260/m2479 v43852/\
    m2484 v23251/m2385 v43837/m2396 v31744/m2405 v45115/m2505;v06359/m2232 v12533/m2240 v09171/m22\
    54 v13013/m2262;v16940/m2270 v22186/m2281 v24893/m2292 v28541/m2299 v18871/m2307 v25883/m2315 \
    v34945/m2324 v37270/m2332 v19538/m2344 v32176/m2357 v29126/m2366 v40969/m2376 v20948/m2388 v33\
    139/m2399 v35905/m2408 v42073/m2420;v06254/m2232 v12554/m2240 v09115/m2254 v12974/m2262;v16962\
    /m2270 v22212/m2281 v24919/m2292 v28583/m2299 v18880/m2307 v25916/m2315 v34954/m2324 v37314/m2\
    332 v19512/m2344 v32193/m2357 v29091/m2366 v40985/m2377 v20935/m2488 v33143/m2495 v35891/m249\
    9 v42079/m2507;v06394/m2232 v12565/m2241 v09176/m2254 v12918/m2261;v16953/m2270 v22194/m2281 v\
    24914/m2292 v28550/m2299 v18872/m2308 v25874/m2315 v34946/m2325 v37260/m2332 v19545/m2344 v321\
    68/m2357 v29130/m2366 v40975/m2376 v20949/m2389 v33131/m2399 v35906/m2409 v42067/m2420;v16958/\
    m2270 v22207/m2281 v24901/m2292 v28565/m2299 v18876/m2307 v25898/m2315 v34938/m2324 v37287/m23\
    32 v19542/m2344 v32183/m2357 v29115/m2366 v40970/m2377 v20950/m2488 v33140/m2495 v35901/m2408 \
    v42074/m2421;v06296/m2232 v12541/m2242 v09122/m2432 v12863/m2262;v16965/m2270 v22217/m2281 v24\
    926/m2292 v28586/m2299 v18881/m2308 v25904/m2315 v34955/m2325 v37309/m2332 v19520/m2344 v32191\
    /m2357 v29108/m2366 v40989/m2377 v20936/m2489 v33141/m2495 v35892/m2500 v42078/m2507;v19456/m2\
    272 v23668/m2283 v27821/m2294 v33339/m2301 v26628/m2311 v32644/m2318 v39181/m2327 v41189/m233\
    5 v23265/m2346 v43855/m2359 v31759/m2368 v45111/m2379 v31004/m2391 v43960/m2402 v39939/m2412 v\
    45782/m2424;v19441/m2272 v23672/m2283 v27851/m2294 v33345/m2301 v26604/m2311 v32654/m2318 v391\
    32/m2327 v41210/m2335 v23247/m2346 v43846/m2361 v31737/m2368 v45117/m2379 v30979/m2490 v43950/\
    m2496 v39899/m2501 v45783/m2508;v19465/m2272 v23679/m2283 v27863/m2294 v33354/m2301 v26647/m23\
    11 v32664/m2318 v39166/m2327 v41200/m2335 v23277/m2346 v43858/m2359 v31759/m2369 v45111/m2380 \
    v31007/m2490 v43961/m2496 v39928/m2501 v45775/m2508;v19463/m2272 v23674/m2285 v27845/m2294 v33\
    348/m2302 v26639/m2311 v32665/m2318 v39184/m2327 v41220/m2335 v23274/m2346 v43845/m2359 v31767\
    /m2368 v45119/m2381 v31006/m2490 v43936/m2402 v39940/m2501 v45786/m2508;v19461/m2273 v23681/m2\
    286 v27830/m2294 v33356/m2302 v26643/m2311 v32667/m2318 v39159/m2327 v41224/m2335 v23271/m234\
    7 v43860/m2362 v31752/m2368 v45113/m2382 v31005/m2490 v43964/m2496 v39923/m2412 v45791/m2425"

/-- The block column at an offset from column 000 in row 040. -/
noncomputable def Row040From000Column (j : Fin 58) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- Check the stored gluing witness at an offset in row 040 from column 000. -/
def Row040From000Test (j : Fin 58) : Bool :=
    treeMaskGluingCellOK block root (blockIndex 40) (Row040From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row040From000Witnesses[j.val]?.getD []) (Row040From000[j.val]?.getD ([], [])).1

/-- The replay condition for the selected cell in row 040 from column 000. -/
abbrev Row040From000Claim (j : Fin 58) : Prop := Row040From000Test j = true

theorem Row040From000Tail : ∀ j : Fin 18, Row040From000Claim (indexAfter (n := 58) 40 j) := by
  exact RowCheck000325.sound (fun j : Fin 18 => Row040From000Test (indexAfter (n := 58) 40 j))
    (by checked_rfl)

theorem Row040From000Check : ∀ j : Fin 58, 40 ≤ j.val + 0 → Row040From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 40) Row040From000Tail j hupper


theorem Row040From000OK (j : Fin 58) (hupper : 40 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 40).val] = some F ∧
      decodeFlag root block.flags[(Row040From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row040From000[j.val]?.getD ([], [])).1 :=
  treeMaskGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row040From000Check j hupper)



/-- The pattern keys and flag relabelings for row 041 starting at column 000. -/
noncomputable def Row041From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v01680 v02406;v07199 v09990 v12018 v13103;v07206 v100\
    04 v11981 v13087;v02604 v03204;v05508 v08352 v09810 v10980;v02687 v03250;v05599 v08413 v09845 \
    v10993;v02659 v03204;v05550 v08352 v09817 v10980;v05592 v08400 v09824 v10986;v02769 v03250;v05\
    613 v08413 v09852 v10993;v07641 v10448 v13039 v13875;v07668 v10553 v13080 v13953;v07698 v1059\
    5 v13095 v13921;v07658 v10630 v13073 v13986;v07688 v10665 v13066 v14032"

/-- The serialization and relabeling witnesses for row 041 from column 000. -/
noncomputable def Row041From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v01680/m128 v02406/m161;v07199/m2064 v09990/m2077 v12\
    018/m2086 v13103/m2105;v07206/m2064 v10004/m2077 v11981/m2086 v13087/m2105;v02604/m146 v03204/\
    m181;v05508/m2069 v08352/m2079 v09810/m2094 v10980/m2107;v02687/m145 v03250/m182;v05599/m2069 \
    v08413/m2079 v09845/m2094 v10993/m2107;v02659/m146 v03204/m183;v05550/m2069 v08352/m2080 v0981\
    7/m2094 v10980/m2109;v05592/m2069 v08400/m2079 v09824/m2094 v10986/m2107;v02769/m146 v03250/m2\
    062;v05613/m2069 v08413/m2080 v09852/m2094 v10993/m2109;v07641/m2073 v10448/m2083 v13039/m209\
    8 v13875/m2112;v07668/m2071 v10553/m2083 v13080/m2098 v13953/m2112;v07698/m2072 v10595/m2083 v\
    13095/m2097 v13921/m2112;v07658/m2073 v10630/m2083 v13073/m2098 v13986/m2112;v07688/m2073 v106\
    65/m2083 v13066/m2098 v14032/m2112"

/-- The block column at an offset from column 000 in row 041. -/
noncomputable def Row041From000Column (j : Fin 58) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- Check the stored gluing witness at an offset in row 041 from column 000. -/
def Row041From000Test (j : Fin 58) : Bool :=
    treeMaskGluingCellOK block root (blockIndex 41) (Row041From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row041From000Witnesses[j.val]?.getD []) (Row041From000[j.val]?.getD ([], [])).1

/-- The replay condition for the selected cell in row 041 from column 000. -/
abbrev Row041From000Claim (j : Fin 58) : Prop := Row041From000Test j = true

theorem Row041From000Tail : ∀ j : Fin 17, Row041From000Claim (indexAfter (n := 58) 41 j) := by
  exact RowCheck000325.sound (fun j : Fin 17 => Row041From000Test (indexAfter (n := 58) 41 j))
    (by checked_rfl)

theorem Row041From000Check : ∀ j : Fin 58, 41 ≤ j.val + 0 → Row041From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 41) Row041From000Tail j hupper


theorem Row041From000OK (j : Fin 58) (hupper : 41 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 41).val] = some F ∧
      decodeFlag root block.flags[(Row041From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row041From000[j.val]?.getD ([], [])).1 :=
  treeMaskGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row041From000Check j hupper)

end EN.Certificate.ReplayGluingRows.Block020.Rows040From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block020.Rows040From000

open EN.Certificate.ReplayGluingRows.Block020



/-- The pattern keys and flag relabelings for row 042 starting at column 000. -/
noncomputable def Row042From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v17750 v23519 v22743 v32190 v22743 v32190 v31400 v40\
    991 v21571 v43748 v23272 v43861 v23272 v43861 v31762 v45123;v17741 v23520 v22732 v32199 v2272\
    1 v32191 v31388 v40989 v21565 v43735 v23261 v43853 v23252 v43838 v31745 v45125;v06345 v12534 v\
    09152 v13020;v16934 v22183 v24888 v28535 v18860 v25876 v34929 v37262 v19530 v32157 v29117 v409\
    55 v20943 v33121 v35896 v42060;v06240 v12564 v09109 v12981;v16944 v22200 v24905 v28557 v18862 \
    v25889 v34931 v37278 v19508 v32163 v29086 v40958 v20934 v33125 v35889 v42063;v06373 v12555 v09\
    152 v12925;v16942 v22191 v24904 v28544 v18860 v25867 v34929 v37252 v19532 v32156 v29118 v4095\
    6 v20943 v33120 v35896 v42059;v16943 v22199 v24896 v28553 v18861 v25885 v34928 v37272 v19531 v\
    32158 v29110 v40955 v20944 v33122 v35895 v42060;v06282 v12542 v09109 v12870;v16945 v22202 v249\
    07 v28559 v18862 v25886 v34931 v37276 v19516 v32161 v29103 v40959 v20934 v33123 v35889 v42062;\
    v19454 v23668 v27815 v33339 v26625 v32647 v39175 v41195 v23263 v43855 v31754 v45111 v30997 v43\
    962 v39935 v45792;v19439 v23674 v27834 v33348 v26601 v32657 v39129 v41216 v23245 v43845 v3173\
    5 v45119 v30978 v43952 v39898 v45799;v19461 v23681 v27837 v33356 v26635 v32674 v39163 v41206 v\
    23271 v43860 v31757 v45113 v31000 v43966 v39927 v45780;v19459 v23672 v27833 v33345 v26632 v326\
    81 v39176 v41233 v23269 v43846 v31761 v45117 v30999 v43938 v39936 v45808;v19458 v23679 v27824 \
    v33354 v26633 v32688 v39156 v41255 v23268 v43858 v31750 v45111 v30998 v43969 v39920 v45792"

/-- The serialization and relabeling witnesses for row 042 from column 000. -/
noncomputable def Row042From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v17750/m2265 v23519/m2275 v22743/m2289 v32190/m2296 \
    v22743/m2305 v32190/m2313 v31400/m2321 v40991/m2330 v21571/m2338 v43748/m2350 v23272/m2364 v43\
    861/m2373 v23272/m2385 v43861/m2396 v31762/m2404 v45123/m2506;v17741/m2267 v23520/m2277 v22732\
    /m2289 v32199/m2296 v22721/m2305 v32191/m2313 v31388/m2322 v40989/m2330 v21565/m2340 v43735/m2\
    352 v23261/m2364 v43853/m2373 v23252/m2385 v43838/m2396 v31745/m2405 v45125/m2506;v06345/m223\
    2 v12534/m2241 v09152/m2253 v13020/m2261;v16934/m2270 v22183/m2281 v24888/m2292 v28535/m2299 v\
    18860/m2307 v25876/m2315 v34929/m2324 v37262/m2332 v19530/m2344 v32157/m2357 v29117/m2366 v409\
    55/m2376 v20943/m2388 v33121/m2399 v35896/m2408 v42060/m2420;v06240/m2232 v12564/m2240 v09109/\
    m2254 v12981/m2262;v16944/m2270 v22200/m2281 v24905/m2292 v28557/m2299 v18862/m2307 v25889/m23\
    15 v34931/m2324 v37278/m2332 v19508/m2344 v32163/m2357 v29086/m2366 v40958/m2377 v20934/m2388 \
    v33125/m2399 v35889/m2408 v42063/m2421;v06373/m2232 v12555/m2241 v09152/m2255 v12925/m2261;v16\
    942/m2270 v22191/m2281 v24904/m2292 v28544/m2299 v18860/m2308 v25867/m2315 v34929/m2325 v37252\
    /m2332 v19532/m2344 v32156/m2357 v29118/m2366 v40956/m2377 v20943/m2389 v33120/m2399 v35896/m2\
    409 v42059/m2421;v16943/m2270 v22199/m2281 v24896/m2292 v28553/m2299 v18861/m2307 v25885/m231\
    5 v34928/m2324 v37272/m2332 v19531/m2344 v32158/m2357 v29110/m2366 v40955/m2377 v20944/m2388 v\
    33122/m2399 v35895/m2408 v42060/m2421;v06282/m2232 v12542/m2243 v09109/m2432 v12870/m2262;v169\
    45/m2270 v22202/m2281 v24907/m2292 v28559/m2299 v18862/m2308 v25886/m2315 v34931/m2325 v37276/\
    m2332 v19516/m2344 v32161/m2357 v29103/m2366 v40959/m2377 v20934/m2389 v33123/m2399 v35889/m24\
    09 v42062/m2421;v19454/m2272 v23668/m2285 v27815/m2294 v33339/m2302 v26625/m2311 v32647/m2318 \
    v39175/m2327 v41195/m2335 v23263/m2346 v43855/m2361 v31754/m2368 v45111/m2381 v30997/m2391 v43\
    962/m2402 v39935/m2412 v45792/m2424;v19439/m2272 v23674/m2283 v27834/m2294 v33348/m2301 v26601\
    /m2311 v32657/m2318 v39129/m2327 v41216/m2335 v23245/m2346 v43845/m2361 v31735/m2368 v45119/m2\
    379 v30978/m2391 v43952/m2402 v39898/m2412 v45799/m2424;v19461/m2272 v23681/m2285 v27837/m229\
    4 v33356/m2301 v26635/m2311 v32674/m2318 v39163/m2327 v41206/m2335 v23271/m2346 v43860/m2361 v\
    31757/m2369 v45113/m2485 v31000/m2391 v43966/m2402 v39927/m2412 v45780/m2425;v19459/m2272 v236\
    72/m2285 v27833/m2294 v33345/m2302 v26632/m2311 v32681/m2318 v39176/m2327 v41233/m2335 v23269/\
    m2346 v43846/m2359 v31761/m2368 v45117/m2381 v30999/m2391 v43938/m2402 v39936/m2412 v45808/m24\
    25;v19458/m2272 v23679/m2285 v27824/m2294 v33354/m2302 v26633/m2311 v32688/m2318 v39156/m2327 \
    v41255/m2335 v23268/m2346 v43858/m2361 v31750/m2368 v45111/m2382 v30998/m2391 v43969/m2402 v39\
    920/m2412 v45792/m2425"

/-- The block column at an offset from column 000 in row 042. -/
noncomputable def Row042From000Column (j : Fin 58) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- Check the stored gluing witness at an offset in row 042 from column 000. -/
def Row042From000Test (j : Fin 58) : Bool :=
    treeMaskGluingCellOK block root (blockIndex 42) (Row042From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row042From000Witnesses[j.val]?.getD []) (Row042From000[j.val]?.getD ([], [])).1

/-- The replay condition for the selected cell in row 042 from column 000. -/
abbrev Row042From000Claim (j : Fin 58) : Prop := Row042From000Test j = true

theorem Row042From000Tail : ∀ j : Fin 16, Row042From000Claim (indexAfter (n := 58) 42 j) := by
  exact RowCheck000325.sound (fun j : Fin 16 => Row042From000Test (indexAfter (n := 58) 42 j))
    (by checked_rfl)

theorem Row042From000Check : ∀ j : Fin 58, 42 ≤ j.val + 0 → Row042From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 42) Row042From000Tail j hupper


theorem Row042From000OK (j : Fin 58) (hupper : 42 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 42).val] = some F ∧
      decodeFlag root block.flags[(Row042From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row042From000[j.val]?.getD ([], [])).1 :=
  treeMaskGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row042From000Check j hupper)



/-- The pattern keys and flag relabelings for row 043 starting at column 000. -/
noncomputable def Row043From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v17738 v23523 v22719 v32203 v22719 v32203 v31383 v4\
    0987 v21563 v43732 v23250 v43836 v23250 v43836 v31739 v45127;v06310 v12544 v09140 v12994;v1693\
    9 v22188 v24891 v28537 v18870 v25882 v34942 v37265 v19524 v32179 v29096 v40964 v20940 v33142 v\
    35885 v42075;v06226 v12553 v09103 v12968;v16961 v22214 v24917 v28570 v18879 v25915 v34949 v372\
    99 v19507 v32205 v29083 v40977 v20933 v33156 v35882 v42082;v06324 v12562 v09140 v12904;v16952 \
    v22196 v24912 v28546 v18870 v25873 v34942 v37255 v19526 v32171 v29097 v40972 v20940 v33134 v35\
    885 v42068;v16957 v22209 v24899 v28561 v18875 v25897 v34936 v37282 v19525 v32186 v29094 v4096\
    4 v20941 v33148 v35884 v42075;v06268 v12532 v09103 v12857;v16964 v22221 v24922 v28572 v18879 v\
    25903 v34949 v37297 v19515 v32201 v29093 v40978 v20933 v33152 v35882 v42081;v19449 v23670 v278\
    18 v33340 v26617 v32652 v39149 v41197 v23257 v43850 v31741 v45114 v30992 v43955 v39914 v45789;\
    v19437 v23677 v27848 v33350 v26599 v32662 v39125 v41218 v23243 v43841 v31732 v45121 v30977 v43\
    949 v39894 v45798;v19452 v23684 v27855 v33358 v26622 v32679 v39146 v41208 v23260 v43852 v3174\
    4 v45115 v30995 v43956 v39911 v45779;v19451 v23676 v27842 v33349 v26619 v32686 v39150 v41235 v\
    23259 v43843 v31743 v45120 v30994 v43934 v39915 v45807;v19450 v23683 v27827 v33357 v26620 v326\
    97 v39145 v41257 v23258 v43851 v31740 v45114 v30993 v43958 v39910 v45789"

/-- The serialization and relabeling witnesses for row 043 from column 000. -/
noncomputable def Row043From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v17738/m2265 v23523/m2275 v22719/m2289 v32203/m229\
    6 v22719/m2305 v32203/m2313 v31383/m2321 v40987/m2330 v21563/m2338 v43732/m2350 v23250/m2364 v\
    43836/m2373 v23250/m2385 v43836/m2396 v31739/m2404 v45127/m2506;v06310/m2232 v12544/m2241 v091\
    40/m2253 v12994/m2261;v16939/m2270 v22188/m2281 v24891/m2292 v28537/m2299 v18870/m2307 v25882/\
    m2315 v34942/m2324 v37265/m2332 v19524/m2344 v32179/m2357 v29096/m2366 v40964/m2376 v20940/m23\
    88 v33142/m2399 v35885/m2408 v42075/m2420;v06226/m2232 v12553/m2243 v09103/m2254 v12968/m2262;\
    v16961/m2270 v22214/m2281 v24917/m2292 v28570/m2299 v18879/m2307 v25915/m2315 v34949/m2324 v37\
    299/m2332 v19507/m2344 v32205/m2357 v29083/m2366 v40977/m2377 v20933/m2388 v33156/m2399 v35882\
    /m2408 v42082/m2421;v06324/m2232 v12562/m2242 v09140/m2255 v12904/m2261;v16952/m2270 v22196/m2\
    281 v24912/m2292 v28546/m2299 v18870/m2308 v25873/m2315 v34942/m2325 v37255/m2332 v19526/m234\
    4 v32171/m2357 v29097/m2366 v40972/m2377 v20940/m2389 v33134/m2399 v35885/m2409 v42068/m2421;v\
    16957/m2270 v22209/m2281 v24899/m2292 v28561/m2299 v18875/m2307 v25897/m2315 v34936/m2324 v372\
    82/m2332 v19525/m2344 v32186/m2357 v29094/m2366 v40964/m2377 v20941/m2388 v33148/m2399 v35884/\
    m2408 v42075/m2421;v06268/m2232 v12532/m2243 v09103/m2432 v12857/m2262;v16964/m2270 v22221/m22\
    81 v24922/m2292 v28572/m2299 v18879/m2308 v25903/m2315 v34949/m2325 v37297/m2332 v19515/m2344 \
    v32201/m2357 v29093/m2366 v40978/m2377 v20933/m2389 v33152/m2399 v35882/m2409 v42081/m2421;v19\
    449/m2272 v23670/m2285 v27818/m2294 v33340/m2302 v26617/m2311 v32652/m2318 v39149/m2327 v41197\
    /m2335 v23257/m2346 v43850/m2361 v31741/m2368 v45114/m2381 v30992/m2391 v43955/m2402 v39914/m2\
    412 v45789/m2424;v19437/m2272 v23677/m2283 v27848/m2294 v33350/m2301 v26599/m2311 v32662/m231\
    8 v39125/m2327 v41218/m2335 v23243/m2346 v43841/m2361 v31732/m2368 v45121/m2379 v30977/m2391 v\
    43949/m2402 v39894/m2412 v45798/m2424;v19452/m2273 v23684/m2284 v27855/m2294 v33358/m2301 v266\
    22/m2311 v32679/m2318 v39146/m2327 v41208/m2335 v23260/m2347 v43852/m2362 v31744/m2368 v45115/\
    m2485 v30995/m2391 v43956/m2402 v39911/m2412 v45779/m2425;v19451/m2272 v23676/m2285 v27842/m22\
    94 v33349/m2302 v26619/m2311 v32686/m2318 v39150/m2327 v41235/m2335 v23259/m2346 v43843/m2359 \
    v31743/m2368 v45120/m2381 v30994/m2391 v43934/m2402 v39915/m2412 v45807/m2425;v19450/m2273 v23\
    683/m2286 v27827/m2294 v33357/m2302 v26620/m2311 v32697/m2318 v39145/m2327 v41257/m2335 v23258\
    /m2347 v43851/m2362 v31740/m2368 v45114/m2382 v30993/m2391 v43958/m2402 v39910/m2412 v45789/m2\
    425"

/-- The block column at an offset from column 000 in row 043. -/
noncomputable def Row043From000Column (j : Fin 58) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- Check the stored gluing witness at an offset in row 043 from column 000. -/
def Row043From000Test (j : Fin 58) : Bool :=
    treeMaskGluingCellOK block root (blockIndex 43) (Row043From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row043From000Witnesses[j.val]?.getD []) (Row043From000[j.val]?.getD ([], [])).1

/-- The replay condition for the selected cell in row 043 from column 000. -/
abbrev Row043From000Claim (j : Fin 58) : Prop := Row043From000Test j = true

theorem Row043From000Tail : ∀ j : Fin 15, Row043From000Claim (indexAfter (n := 58) 43 j) := by
  exact RowCheck000325.sound (fun j : Fin 15 => Row043From000Test (indexAfter (n := 58) 43 j))
    (by checked_rfl)

theorem Row043From000Check : ∀ j : Fin 58, 43 ≤ j.val + 0 → Row043From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 43) Row043From000Tail j hupper


theorem Row043From000OK (j : Fin 58) (hupper : 43 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 43).val] = some F ∧
      decodeFlag root block.flags[(Row043From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row043From000[j.val]?.getD ([], [])).1 :=
  treeMaskGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row043From000Check j hupper)

end EN.Certificate.ReplayGluingRows.Block020.Rows040From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block020.Rows040From000

open EN.Certificate.ReplayGluingRows.Block020



/-- The pattern keys and flag relabelings for row 044 starting at column 000. -/
noncomputable def Row044From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v01709 v03233;v04323 v06715 v07787 v10536;v01736 v\
    03244;v04341 v06734 v07807 v10578;v01725 v03146;v04329 v06674 v07793 v10487;v04335 v06721 v077\
    61 v10543;v01749 v03190;v04348 v06728 v07814 v10571;v07716 v12835 v11121 v14726;v07735 v12854 \
    v11141 v14765;v07748 v12860 v11162 v14779;v07729 v12842 v11134 v14740;v07722 v12848 v11088 v14\
    733"

/-- The serialization and relabeling witnesses for row 044 from column 000. -/
noncomputable def Row044From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v01709/m357 v03233/m398;v04323/m2179 v06715/m2195 \
    v07787/m2209 v10536/m2219;v01736/m359 v03244/m400;v04341/m2179 v06734/m2195 v07807/m2209 v1057\
    8/m2219;v01725/m358 v03146/m399;v04329/m2180 v06674/m2196 v07793/m2209 v10487/m2219;v04335/m21\
    79 v06721/m2195 v07761/m2209 v10543/m2219;v01749/m1741 v03190/m401;v04348/m2180 v06728/m2196 v\
    07814/m2209 v10571/m2219;v07716/m2186 v12835/m2199 v11121/m2212 v14726/m2223;v07735/m2186 v128\
    54/m2199 v11141/m2212 v14765/m2223;v07748/m2186 v12860/m2199 v11162/m2212 v14779/m2223;v07729/\
    m2187 v12842/m2200 v11134/m2212 v14740/m2223;v07722/m2186 v12848/m2199 v11088/m2212 v14733/m22\
    23"

/-- The block column at an offset from column 000 in row 044. -/
noncomputable def Row044From000Column (j : Fin 58) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- Check the stored gluing witness at an offset in row 044 from column 000. -/
def Row044From000Test (j : Fin 58) : Bool :=
    treeMaskGluingCellOK block root (blockIndex 44) (Row044From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row044From000Witnesses[j.val]?.getD []) (Row044From000[j.val]?.getD ([], [])).1

/-- The replay condition for the selected cell in row 044 from column 000. -/
abbrev Row044From000Claim (j : Fin 58) : Prop := Row044From000Test j = true

theorem Row044From000Tail : ∀ j : Fin 14, Row044From000Claim (indexAfter (n := 58) 44 j) := by
  exact RowCheck000325.sound (fun j : Fin 14 => Row044From000Test (indexAfter (n := 58) 44 j))
    (by checked_rfl)

theorem Row044From000Check : ∀ j : Fin 58, 44 ≤ j.val + 0 → Row044From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 44) Row044From000Tail j hupper


theorem Row044From000OK (j : Fin 58) (hupper : 44 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 44).val] = some F ∧
      decodeFlag root block.flags[(Row044From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row044From000[j.val]?.getD ([], [])).1 :=
  treeMaskGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row044From000Check j hupper)



/-- The pattern keys and flag relabelings for row 045 starting at column 000. -/
noncomputable def Row045From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v16065 v16624 v17179 v18755 v17179 v18755 v25004 \
    v27347 v17488 v25254 v20296 v28813 v20296 v28813 v29840 v37416;v04341 v06734 v07807 v10578;v16\
    068 v16627 v17183 v18762 v17183 v18762 v25006 v27352 v17490 v25256 v20299 v28816 v20299 v2881\
    6 v29842 v37418;v04329 v06674 v07729 v10431;v16066 v16618 v17180 v18747 v17168 v18738 v24990 v\
    27338 v17489 v25248 v20297 v28798 v20285 v28789 v29833 v37398;v16067 v16625 v17174 v18756 v171\
    81 v18757 v24998 v27348 v17485 v25241 v20278 v28779 v20291 v28806 v29824 v37408;v04348 v06728 \
    v07800 v10550;v16069 v16626 v17184 v18761 v17182 v18758 v25005 v27350 v17491 v25255 v20300 v28\
    815 v20298 v28814 v29841 v37417;v17166 v22357 v19266 v26327 v24986 v28599 v35066 v37339 v2028\
    3 v32389 v21195 v33617 v29831 v41015 v36189 v42168;v17170 v22361 v19270 v26334 v24991 v28606 v\
    35069 v37347 v20286 v32394 v21202 v33624 v29834 v41021 v36195 v42177;v17172 v22362 v19273 v263\
    36 v24994 v28607 v35071 v37348 v20288 v32391 v21199 v33620 v29839 v41023 v36192 v42171;v17168 \
    v22358 v19268 v26329 v24987 v28589 v35055 v37318 v20285 v32381 v21197 v33608 v29832 v40994 v36\
    176 v42147;v17167 v22359 v19260 v26328 v24989 v28601 v35048 v37340 v20276 v32372 v21188 v3358\
    7 v29823 v41005 v36168 v42135"

/-- The serialization and relabeling witnesses for row 045 from column 000. -/
noncomputable def Row045From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v16065/m2436 v16624/m2442 v17179/m2447 v1875\
      5/m2450 v17179/m2452 v18755/m2455 v25004/m2457 v27347/m2460 v17488/m2465 v25254/m2474 v2\
      0296/m2480 v28813/m2486 v20296/m2491 v28813/m2497 v29840/m2502 v37416/m2509;v04341/m242\
      6 v06734/m2429 v07807/m2433 v10578/m2435;v16068/m2436 v16627/m2442 v17183/m2447 v18762/m\
      2450 v17183/m2452 v18762/m2455 v25006/m2457 v27352/m2460 v17490/m2465 v25256/m2474 v2029\
      9/m2480 v28816/m2486 v20299/m2491 v28816/m2497 v29842/m2502 v37418/m2509;v04329/m2427 v0\
      6674/m2430 v07729/m2433 v10431/m2435;v16066/m2438 v16618/m2444 v17180/m2447 v18747/m245\
      0 v17168/m2452 v18738/m2455 v24990/m2457 v27338/m2460 v17489/m2467 v25248/m2476 v20297/m\
      2480 v28798/m2486 v20285/m2491 v28789/m2497 v29833/m2503 v37398/m2509;v16067/m2437 v1662\
      5/m2443 v17174/m2447 v18756/m2450 v17181/m2452 v18757/m2455 v24998/m2457 v27348/m2460 v1\
      7485/m2466 v25241/m2475 v20278/m2480 v28779/m2486 v20291/m2491 v28806/m2497 v29824/m250\
      3 v37408/m2509;v04348/m2427 v06728/m2430 v07800/m2433 v10550/m2435;v16069/m2438 v16626/m\
      2444 v17184/m2447 v18761/m2450 v17182/m2452 v18758/m2455 v25005/m2457 v27350/m2460 v1749\
      1/m2467 v25255/m2476 v20300/m2480 v28815/m2486 v20298/m2491 v28814/m2497 v29841/m2503 v3\
      7417/m2509;v17166/m2440 v22357/m2445 v19266/m2449 v26327/m2451 v24986/m2453 v28599/m245\
      6 v35066/m2458 v37339/m2461 v20283/m2469 v32389/m2477 v21195/m2482 v33617/m2487 v29831/m\
      2492 v41015/m2498 v36189/m2504 v42168/m2510;v17170/m2440 v22361/m2445 v19270/m2449 v2633\
      4/m2451 v24991/m2453 v28606/m2456 v35069/m2458 v37347/m2461 v20286/m2469 v32394/m2477 v2\
      1202/m2482 v33624/m2487 v29834/m2492 v41021/m2498 v36195/m2504 v42177/m2510;v17172/m244\
      0 v22362/m2445 v19273/m2449 v26336/m2451 v24994/m2453 v28607/m2456 v35071/m2458 v37348/m\
      2461 v20288/m2469 v32391/m2477 v21199/m2482 v33620/m2487 v29839/m2492 v41023/m2498 v3619\
      2/m2504 v42171/m2510;v17168/m2441 v22358/m2446 v19268/m2449 v26329/m2451 v24987/m2454 v2\
      8589/m2456 v35055/m2458 v37318/m2461 v20285/m2470 v32381/m2478 v21197/m2482 v33608/m248\
      7 v29832/m2492 v40994/m2498 v36176/m2504 v42147/m2510;v17167/m2440 v22359/m2445 v19260/m\
      2449 v26328/m2451 v24989/m2453 v28601/m2456 v35048/m2458 v37340/m2461 v20276/m2469 v3237\
      2/m2477 v21188/m2482 v33587/m2487 v29823/m2493 v41005/m2498 v36168/m2504 v42135/m2510"

/-- The block column at an offset from column 000 in row 045. -/
noncomputable def Row045From000Column (j : Fin 58) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- Check the stored gluing witness at an offset in row 045 from column 000. -/
def Row045From000Test (j : Fin 58) : Bool :=
    treeMaskGluingCellOK block root (blockIndex 45) (Row045From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row045From000Witnesses[j.val]?.getD []) (Row045From000[j.val]?.getD ([], [])).1

/-- The replay condition for the selected cell in row 045 from column 000. -/
abbrev Row045From000Claim (j : Fin 58) : Prop := Row045From000Test j = true

theorem Row045From000Tail : ∀ j : Fin 13, Row045From000Claim (indexAfter (n := 58) 45 j) := by
  exact RowCheck000325.sound (fun j : Fin 13 => Row045From000Test (indexAfter (n := 58) 45 j))
    (by checked_rfl)

theorem Row045From000Check : ∀ j : Fin 58, 45 ≤ j.val + 0 → Row045From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 45) Row045From000Tail j hupper


theorem Row045From000OK (j : Fin 58) (hupper : 45 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 45).val] = some F ∧
      decodeFlag root block.flags[(Row045From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row045From000[j.val]?.getD ([], [])).1 :=
  treeMaskGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row045From000Check j hupper)

end EN.Certificate.ReplayGluingRows.Block020.Rows040From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block020.Rows040From000

open EN.Certificate.ReplayGluingRows.Block020



/-- The pattern keys and flag relabelings for row 046 starting at column 000. -/
noncomputable def Row046From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v01704 v03228;v04365 v06798 v07847 v10725;v0174\
    9 v03196;v04348 v06702 v07814 v10529;v04359 v06759 v07774 v10620;v01720 v03140;v04371 v06785 v\
    07853 v10718;v07735 v12854 v11141 v14765;v07827 v12965 v11202 v14861;v07840 v12971 v11222 v148\
    67;v07800 v12900 v11182 v14843;v07767 v12940 v11101 v14811"

/-- The serialization and relabeling witnesses for row 046 from column 000. -/
noncomputable def Row046From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v01704/m359 v03228/m400;v04365/m2179 v06798/m219\
    5 v07847/m2209 v10725/m2219;v01749/m360 v03196/m399;v04348/m2182 v06702/m2196 v07814/m2210 v10\
    529/m2219;v04359/m2179 v06759/m2195 v07774/m2209 v10620/m2219;v01720/m360 v03140/m401;v04371/m\
    2180 v06785/m2196 v07853/m2209 v10718/m2219;v07735/m2186 v12854/m2199 v11141/m2212 v14765/m222\
    3;v07827/m2186 v12965/m2199 v11202/m2212 v14861/m2222;v07840/m2186 v12971/m2199 v11222/m2212 v\
    14867/m2222;v07800/m2187 v12900/m2200 v11182/m2212 v14843/m2223;v07767/m2186 v12940/m2199 v111\
    01/m2212 v14811/m2223"

/-- The block column at an offset from column 000 in row 046. -/
noncomputable def Row046From000Column (j : Fin 58) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- Check the stored gluing witness at an offset in row 046 from column 000. -/
def Row046From000Test (j : Fin 58) : Bool :=
    treeMaskGluingCellOK block root (blockIndex 46) (Row046From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row046From000Witnesses[j.val]?.getD []) (Row046From000[j.val]?.getD ([], [])).1

/-- The replay condition for the selected cell in row 046 from column 000. -/
abbrev Row046From000Claim (j : Fin 58) : Prop := Row046From000Test j = true

theorem Row046From000Tail : ∀ j : Fin 12, Row046From000Claim (indexAfter (n := 58) 46 j) := by
  exact RowCheck000325.sound (fun j : Fin 12 => Row046From000Test (indexAfter (n := 58) 46 j))
    (by checked_rfl)

theorem Row046From000Check : ∀ j : Fin 58, 46 ≤ j.val + 0 → Row046From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 46) Row046From000Tail j hupper


theorem Row046From000OK (j : Fin 58) (hupper : 46 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 46).val] = some F ∧
      decodeFlag root block.flags[(Row046From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row046From000[j.val]?.getD ([], [])).1 :=
  treeMaskGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row046From000Check j hupper)



/-- The pattern keys and flag relabelings for row 047 starting at column 000. -/
noncomputable def Row047From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v16073 v16638 v17193 v18790 v17193 v18790 v2501\
    3 v27373 v17493 v25264 v20307 v28831 v20307 v28831 v29851 v37429;v04348 v06702 v07742 v10473;v\
    16069 v16622 v17184 v18754 v17171 v18745 v24993 v27346 v17491 v25251 v20300 v28801 v20287 v287\
    92 v29836 v37401;v16072 v16632 v17177 v18769 v17188 v18775 v25001 v27360 v17486 v25243 v20280 \
    v28782 v20293 v28809 v29827 v37411;v04371 v06785 v07834 v10655;v16074 v16636 v17194 v18789 v17\
    191 v18780 v25010 v27369 v17494 v25261 v20308 v28827 v20304 v28822 v29847 v37424;v17170 v2236\
    1 v19270 v26334 v24991 v28606 v35069 v37347 v20286 v32394 v21202 v33624 v29834 v41021 v36195 v\
    42177;v17190 v22385 v19284 v26376 v25008 v28648 v35078 v37391 v20303 v32415 v21225 v33659 v298\
    45 v41060 v36212 v42222;v17192 v22386 v19287 v26378 v25011 v28649 v35080 v37392 v20305 v32405 \
    v21219 v33645 v29850 v41062 v36206 v42201;v17182 v22369 v19277 v26351 v24992 v28596 v35057 v37\
    326 v20298 v32387 v21209 v33615 v29835 v41000 v36180 v42156;v17176 v22376 v19263 v26343 v2500\
    0 v28623 v35050 v37356 v20279 v32377 v21193 v33594 v29826 v41011 v36172 v42144"

/-- The serialization and relabeling witnesses for row 047 from column 000. -/
noncomputable def Row047From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v16073/m2436 v16638/m2442 v17193/m2447 v18790/m\
    2450 v17193/m2452 v18790/m2455 v25013/m2457 v27373/m2460 v17493/m2465 v25264/m2474 v20307/m248\
    0 v28831/m2486 v20307/m2491 v28831/m2497 v29851/m2502 v37429/m2509;v04348/m2428 v06702/m2430 v\
    07742/m2433 v10473/m2435;v16069/m2439 v16622/m2444 v17184/m2448 v18754/m2450 v17171/m2452 v187\
    45/m2455 v24993/m2457 v27346/m2460 v17491/m2468 v25251/m2476 v20300/m2481 v28801/m2486 v20287/\
    m2491 v28792/m2497 v29836/m2503 v37401/m2509;v16072/m2437 v16632/m2443 v17177/m2447 v18769/m24\
    50 v17188/m2452 v18775/m2455 v25001/m2457 v27360/m2460 v17486/m2466 v25243/m2475 v20280/m2480 \
    v28782/m2486 v20293/m2491 v28809/m2497 v29827/m2503 v37411/m2509;v04371/m2427 v06785/m2430 v07\
    834/m2433 v10655/m2435;v16074/m2438 v16636/m2444 v17194/m2447 v18789/m2450 v17191/m2452 v18780\
    /m2455 v25010/m2457 v27369/m2460 v17494/m2467 v25261/m2476 v20308/m2480 v28827/m2486 v20304/m2\
    491 v28822/m2497 v29847/m2503 v37424/m2509;v17170/m2440 v22361/m2445 v19270/m2449 v26334/m245\
    1 v24991/m2453 v28606/m2456 v35069/m2458 v37347/m2461 v20286/m2469 v32394/m2477 v21202/m2482 v\
    33624/m2487 v29834/m2492 v41021/m2498 v36195/m2504 v42177/m2510;v17190/m2440 v22385/m2445 v192\
    84/m2449 v26376/m2451 v25008/m2453 v28648/m2456 v35078/m2458 v37391/m2461 v20303/m2469 v32415/\
    m2477 v21225/m2482 v33659/m2487 v29845/m2492 v41060/m2498 v36212/m2504 v42222/m2510;v17192/m24\
    40 v22386/m2445 v19287/m2449 v26378/m2451 v25011/m2453 v28649/m2456 v35080/m2458 v37392/m2461 \
    v20305/m2469 v32405/m2477 v21219/m2482 v33645/m2487 v29850/m2492 v41062/m2498 v36206/m2504 v42\
    201/m2510;v17182/m2441 v22369/m2446 v19277/m2449 v26351/m2451 v24992/m2454 v28596/m2456 v35057\
    /m2458 v37326/m2461 v20298/m2470 v32387/m2478 v21209/m2482 v33615/m2487 v29835/m2493 v41000/m2\
    498 v36180/m2504 v42156/m2510;v17176/m2440 v22376/m2445 v19263/m2449 v26343/m2451 v25000/m245\
    4 v28623/m2456 v35050/m2458 v37356/m2461 v20279/m2469 v32377/m2477 v21193/m2482 v33594/m2487 v\
    29826/m2493 v41011/m2498 v36172/m2504 v42144/m2510"

/-- The block column at an offset from column 000 in row 047. -/
noncomputable def Row047From000Column (j : Fin 58) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- Check the stored gluing witness at an offset in row 047 from column 000. -/
def Row047From000Test (j : Fin 58) : Bool :=
    treeMaskGluingCellOK block root (blockIndex 47) (Row047From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row047From000Witnesses[j.val]?.getD []) (Row047From000[j.val]?.getD ([], [])).1

/-- The replay condition for the selected cell in row 047 from column 000. -/
abbrev Row047From000Claim (j : Fin 58) : Prop := Row047From000Test j = true

theorem Row047From000Tail : ∀ j : Fin 11, Row047From000Claim (indexAfter (n := 58) 47 j) := by
  exact RowCheck000325.sound (fun j : Fin 11 => Row047From000Test (indexAfter (n := 58) 47 j))
    (by checked_rfl)

theorem Row047From000Check : ∀ j : Fin 58, 47 ≤ j.val + 0 → Row047From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 47) Row047From000Tail j hupper


theorem Row047From000OK (j : Fin 58) (hupper : 47 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 47).val] = some F ∧
      decodeFlag root block.flags[(Row047From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row047From000[j.val]?.getD ([], [])).1 :=
  treeMaskGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row047From000Check j hupper)

end EN.Certificate.ReplayGluingRows.Block020.Rows040From000
end
end
end

/- ENReplay.Batches.GluingBlock020.B0004 -/
section
noncomputable section

section
namespace EN.Certificate.ReplayGluingRows.Block020.Rows048From000

open EN.Certificate.ReplayGluingRows.Block020



/-- The pattern keys and flag relabelings for row 048 starting at column 000. -/
noncomputable def Row048From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v01725 v03125;v04329 v06667 v07729 v10424;v043\
    35 v06681 v07722 v10438;v01749 v03174;v04348 v06695 v07742 v10466;v07729 v12842 v11127 v14694;\
    v07800 v12900 v11148 v14712;v07821 v12907 v11169 v14718;v07793 v12886 v11134 v14708;v07761 v12\
    893 v11088 v14701"

/-- The serialization and relabeling witnesses for row 048 from column 000. -/
noncomputable def Row048From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v01725/m363 v03125/m398;v04329/m2184 v06667/m2\
    195 v07729/m2210 v10424/m2219;v04335/m2181 v06681/m2195 v07722/m2209 v10438/m2219;v01749/m364 \
    v03174/m401;v04348/m2183 v06695/m2195 v07742/m2210 v10466/m2219;v07729/m2186 v12842/m2199 v111\
    27/m2212 v14694/m2223;v07800/m2186 v12900/m2199 v11148/m2213 v14712/m2222;v07821/m2186 v12907/\
    m2199 v11169/m2213 v14718/m2222;v07793/m2186 v12886/m2199 v11134/m2213 v14708/m2223;v07761/m21\
    86 v12893/m2199 v11088/m2213 v14701/m2223"

/-- The block column at an offset from column 000 in row 048. -/
noncomputable def Row048From000Column (j : Fin 58) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- Check the stored gluing witness at an offset in row 048 from column 000. -/
def Row048From000Test (j : Fin 58) : Bool :=
    treeMaskGluingCellOK block root (blockIndex 48) (Row048From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row048From000Witnesses[j.val]?.getD []) (Row048From000[j.val]?.getD ([], [])).1

/-- The replay condition for the selected cell in row 048 from column 000. -/
abbrev Row048From000Claim (j : Fin 58) : Prop := Row048From000Test j = true

theorem Row048From000Tail : ∀ j : Fin 10, Row048From000Claim (indexAfter (n := 58) 48 j) := by
  exact RowCheck000325.sound (fun j : Fin 10 => Row048From000Test (indexAfter (n := 58) 48 j))
    (by checked_rfl)

theorem Row048From000Check : ∀ j : Fin 58, 48 ≤ j.val + 0 → Row048From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 48) Row048From000Tail j hupper


theorem Row048From000OK (j : Fin 58) (hupper : 48 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 48).val] = some F ∧
      decodeFlag root block.flags[(Row048From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row048From000[j.val]?.getD ([], [])).1 :=
  treeMaskGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row048From000Check j hupper)



/-- The pattern keys and flag relabelings for row 049 starting at column 000. -/
noncomputable def Row049From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v16066 v16617 v17168 v18737 v17168 v18737 v24\
    987 v27337 v17489 v25247 v20285 v28787 v20285 v28787 v29832 v37396;v16067 v16619 v17167 v1873\
    9 v17181 v18749 v24989 v27340 v17485 v25239 v20276 v28776 v20291 v28797 v29823 v37397;v04348 v\
    06695 v07800 v10501;v16069 v16621 v17171 v18744 v17182 v18750 v24992 v27344 v17491 v25250 v202\
    87 v28791 v20298 v28799 v29835 v37400;v17168 v22358 v19267 v26317 v24990 v28600 v35067 v37329 \
    v20285 v32381 v21196 v33598 v29833 v41017 v36190 v42158;v17182 v22369 v19271 v26324 v25005 v28\
    615 v35070 v37337 v20298 v32387 v21203 v33605 v29841 v41038 v36196 v42167;v17185 v22370 v1927\
    4 v26326 v25007 v28616 v35072 v37338 v20301 v32383 v21200 v33601 v29844 v41040 v36193 v42161;v\
    17180 v22366 v19268 v26319 v24990 v28590 v35055 v37317 v20297 v32380 v21197 v33597 v29833 v409\
    96 v36176 v42146;v17174 v22367 v19260 v26318 v24998 v28610 v35048 v37330 v20278 v32371 v21188 \
    v33585 v29824 v41007 v36168 v42134"

/-- The serialization and relabeling witnesses for row 049 from column 000. -/
noncomputable def Row049From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v16066/m2515 v16617/m2442 v17168/m2448 v18737\
    /m2450 v17168/m2525 v18737/m2455 v24987/m2457 v27337/m2460 v17489/m2537 v25247/m2474 v20285/m2\
    481 v28787/m2486 v20285/m2547 v28787/m2497 v29832/m2502 v37396/m2509;v16067/m2513 v16619/m244\
    3 v17167/m2447 v18739/m2450 v17181/m2525 v18749/m2455 v24989/m2528 v27340/m2532 v17485/m2535 v\
    25239/m2475 v20276/m2480 v28776/m2486 v20291/m2547 v28797/m2497 v29823/m2503 v37397/m2553;v043\
    48/m2511 v06695/m2429 v07800/m2512 v10501/m2435;v16069/m2514 v16621/m2442 v17171/m2448 v18744/\
    m2450 v17182/m2525 v18750/m2455 v24992/m2528 v27344/m2532 v17491/m2536 v25250/m2474 v20287/m24\
    81 v28791/m2486 v20298/m2547 v28799/m2497 v29835/m2502 v37400/m2553;v17168/m2440 v22358/m2445 \
    v19267/m2449 v26317/m2451 v24990/m2453 v28600/m2456 v35067/m2458 v37329/m2461 v20285/m2469 v32\
    381/m2477 v21196/m2482 v33598/m2487 v29833/m2492 v41017/m2498 v36190/m2504 v42158/m2510;v17182\
    /m2440 v22369/m2445 v19271/m2522 v26324/m2451 v25005/m2453 v28615/m2456 v35070/m2529 v37337/m2\
    461 v20298/m2469 v32387/m2477 v21203/m2544 v33605/m2487 v29841/m2492 v41038/m2498 v36196/m255\
    0 v42167/m2510;v17185/m2440 v22370/m2445 v19274/m2522 v26326/m2451 v25007/m2453 v28616/m2456 v\
    35072/m2529 v37338/m2461 v20301/m2469 v32383/m2477 v21200/m2544 v33601/m2487 v29844/m2493 v410\
    40/m2498 v36193/m2550 v42161/m2510;v17180/m2440 v22366/m2445 v19268/m2522 v26319/m2451 v24990/\
    m2454 v28590/m2456 v35055/m2529 v37317/m2461 v20297/m2469 v32380/m2477 v21197/m2544 v33597/m24\
    87 v29833/m2493 v40996/m2498 v36176/m2550 v42146/m2510;v17174/m2440 v22367/m2445 v19260/m2522 \
    v26318/m2451 v24998/m2454 v28610/m2456 v35048/m2529 v37330/m2461 v20278/m2469 v32371/m2477 v21\
    188/m2544 v33585/m2487 v29824/m2493 v41007/m2498 v36168/m2550 v42134/m2510"

/-- The block column at an offset from column 000 in row 049. -/
noncomputable def Row049From000Column (j : Fin 58) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- Check the stored gluing witness at an offset in row 049 from column 000. -/
def Row049From000Test (j : Fin 58) : Bool :=
    treeMaskGluingCellOK block root (blockIndex 49) (Row049From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row049From000Witnesses[j.val]?.getD []) (Row049From000[j.val]?.getD ([], [])).1

/-- The replay condition for the selected cell in row 049 from column 000. -/
abbrev Row049From000Claim (j : Fin 58) : Prop := Row049From000Test j = true

theorem Row049From000Tail : ∀ j : Fin 9, Row049From000Claim (indexAfter (n := 58) 49 j) := by
  exact RowCheck000325.sound (fun j : Fin 9 => Row049From000Test (indexAfter (n := 58) 49 j))
    (by checked_rfl)

theorem Row049From000Check : ∀ j : Fin 58, 49 ≤ j.val + 0 → Row049From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 49) Row049From000Tail j hupper


theorem Row049From000OK (j : Fin 58) (hupper : 49 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 49).val] = some F ∧
      decodeFlag root block.flags[(Row049From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row049From000[j.val]?.getD ([], [])).1 :=
  treeMaskGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row049From000Check j hupper)

end EN.Certificate.ReplayGluingRows.Block020.Rows048From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block020.Rows048From000

open EN.Certificate.ReplayGluingRows.Block020



/-- The pattern keys and flag relabelings for row 050 starting at column 000. -/
noncomputable def Row050From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v16071 v16630 v17175 v18764 v17175 v18764 v2\
    4997 v27354 v17484 v25240 v20277 v28778 v20277 v28778 v29821 v37407;v04359 v06753 v07767 v1059\
    2;v16072 v16631 v17188 v18774 v17176 v18765 v25000 v27358 v17486 v25242 v20293 v28808 v20279 v\
    28780 v29826 v37410;v17169 v22360 v19269 v26330 v24988 v28602 v35061 v37341 v20284 v32390 v211\
    98 v33618 v29822 v41016 v36183 v42169;v17187 v22381 v19281 v26358 v24999 v28630 v35063 v37364 \
    v20292 v32400 v21214 v33632 v29825 v41030 v36187 v42186;v17189 v22382 v19283 v26360 v25002 v28\
    631 v35064 v37365 v20294 v32397 v21212 v33628 v29830 v41032 v36185 v42180;v17181 v22368 v1927\
    6 v26347 v24989 v28592 v35054 v37320 v20291 v32382 v21206 v33609 v29823 v40995 v36175 v42148;v\
    17175 v22375 v19262 v26339 v24997 v28619 v35047 v37350 v20277 v32373 v21190 v33588 v29821 v410\
    06 v36167 v42136"

/-- The serialization and relabeling witnesses for row 050 from column 000. -/
noncomputable def Row050From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v16071/m2436 v16630/m2442 v17175/m2447 v1876\
    4/m2450 v17175/m2452 v18764/m2455 v24997/m2457 v27354/m2460 v17484/m2465 v25240/m2474 v20277/m\
    2480 v28778/m2486 v20277/m2491 v28778/m2497 v29821/m2502 v37407/m2509;v04359/m2428 v06753/m243\
    0 v07767/m2433 v10592/m2435;v16072/m2439 v16631/m2444 v17188/m2448 v18774/m2450 v17176/m2452 v\
    18765/m2455 v25000/m2528 v27358/m2532 v17486/m2468 v25242/m2476 v20293/m2481 v28808/m2486 v202\
    79/m2491 v28780/m2497 v29826/m2502 v37410/m2553;v17169/m2440 v22360/m2445 v19269/m2449 v26330/\
    m2451 v24988/m2453 v28602/m2456 v35061/m2458 v37341/m2461 v20284/m2469 v32390/m2477 v21198/m24\
    82 v33618/m2487 v29822/m2492 v41016/m2498 v36183/m2504 v42169/m2510;v17187/m2440 v22381/m2445 \
    v19281/m2449 v26358/m2451 v24999/m2453 v28630/m2456 v35063/m2458 v37364/m2461 v20292/m2469 v32\
    400/m2477 v21214/m2482 v33632/m2487 v29825/m2492 v41030/m2498 v36187/m2504 v42186/m2510;v17189\
    /m2440 v22382/m2445 v19283/m2449 v26360/m2451 v25002/m2453 v28631/m2456 v35064/m2458 v37365/m2\
    461 v20294/m2469 v32397/m2477 v21212/m2482 v33628/m2487 v29830/m2492 v41032/m2498 v36185/m250\
    4 v42180/m2510;v17181/m2441 v22368/m2446 v19276/m2449 v26347/m2451 v24989/m2454 v28592/m2456 v\
    35054/m2458 v37320/m2461 v20291/m2470 v32382/m2478 v21206/m2482 v33609/m2487 v29823/m2492 v409\
    95/m2498 v36175/m2504 v42148/m2510;v17175/m2440 v22375/m2445 v19262/m2449 v26339/m2451 v24997/\
    m2454 v28619/m2456 v35047/m2458 v37350/m2461 v20277/m2469 v32373/m2477 v21190/m2482 v33588/m24\
    87 v29821/m2492 v41006/m2498 v36167/m2504 v42136/m2510"

/-- The block column at an offset from column 000 in row 050. -/
noncomputable def Row050From000Column (j : Fin 58) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- Check the stored gluing witness at an offset in row 050 from column 000. -/
def Row050From000Test (j : Fin 58) : Bool :=
    treeMaskGluingCellOK block root (blockIndex 50) (Row050From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row050From000Witnesses[j.val]?.getD []) (Row050From000[j.val]?.getD ([], [])).1

/-- The replay condition for the selected cell in row 050 from column 000. -/
abbrev Row050From000Claim (j : Fin 58) : Prop := Row050From000Test j = true

theorem Row050From000Tail : ∀ j : Fin 8, Row050From000Claim (indexAfter (n := 58) 50 j) := by
  exact RowCheck000325.sound (fun j : Fin 8 => Row050From000Test (indexAfter (n := 58) 50 j))
    (by checked_rfl)

theorem Row050From000Check : ∀ j : Fin 58, 50 ≤ j.val + 0 → Row050From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 50) Row050From000Tail j hupper


theorem Row050From000OK (j : Fin 58) (hupper : 50 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 50).val] = some F ∧
      decodeFlag root block.flags[(Row050From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row050From000[j.val]?.getD ([], [])).1 :=
  treeMaskGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row050From000Check j hupper)



/-- The pattern keys and flag relabelings for row 051 starting at column 000. -/
noncomputable def Row051From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v01720 v03120;v04371 v06778 v07834 v10648;v\
    07742 v12867 v11148 v14744;v07834 v12978 v11208 v14764;v07860 v12997 v11229 v14771;v07814 v129\
    21 v11182 v14750;v07774 v12953 v11101 v14757"

/-- The serialization and relabeling witnesses for row 051 from column 000. -/
noncomputable def Row051From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v01720/m364 v03120/m400;v04371/m2184 v\
      06778/m2195 v07834/m2210 v10648/m2219;v07742/m2186 v12867/m2199 v11148/m2212 v14744/m222\
      2;v07834/m2186 v12978/m2199 v11208/m2212 v14764/m2222;v07860/m2186 v12997/m2199 v11229/m\
      2213 v14771/m2222;v07814/m2187 v12921/m2200 v11182/m2213 v14750/m2222;v07774/m2186 v1295\
      3/m2199 v11101/m2213 v14757/m2222"

/-- The block column at an offset from column 000 in row 051. -/
noncomputable def Row051From000Column (j : Fin 58) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- Check the stored gluing witness at an offset in row 051 from column 000. -/
def Row051From000Test (j : Fin 58) : Bool :=
    treeMaskGluingCellOK block root (blockIndex 51) (Row051From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row051From000Witnesses[j.val]?.getD []) (Row051From000[j.val]?.getD ([], [])).1

/-- The replay condition for the selected cell in row 051 from column 000. -/
abbrev Row051From000Claim (j : Fin 58) : Prop := Row051From000Test j = true

theorem Row051From000Tail : ∀ j : Fin 7, Row051From000Claim (indexAfter (n := 58) 51 j) := by
  exact RowCheck000325.sound (fun j : Fin 7 => Row051From000Test (indexAfter (n := 58) 51 j))
    (by checked_rfl)

theorem Row051From000Check : ∀ j : Fin 58, 51 ≤ j.val + 0 → Row051From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 51) Row051From000Tail j hupper


theorem Row051From000OK (j : Fin 58) (hupper : 51 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 51).val] = some F ∧
      decodeFlag root block.flags[(Row051From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row051From000[j.val]?.getD ([], [])).1 :=
  treeMaskGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row051From000Check j hupper)

end EN.Certificate.ReplayGluingRows.Block020.Rows048From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block020.Rows048From000

open EN.Certificate.ReplayGluingRows.Block020



/-- The pattern keys and flag relabelings for row 052 starting at column 000. -/
noncomputable def Row052From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v16074 v16635 v17191 v18779 v17191 v18779 \
    v25009 v27367 v17494 v25260 v20304 v28821 v20304 v28821 v29846 v37423;v17171 v22363 v19271 v26\
    331 v24993 v28608 v35070 v37345 v20287 v32393 v21203 v33622 v29836 v41022 v36196 v42176;v1719\
    1 v22387 v19285 v26364 v25010 v28650 v35079 v37386 v20304 v32413 v21226 v33654 v29847 v41061 v\
    36213 v42221;v17195 v22390 v19288 v26366 v25014 v28652 v35081 v37387 v20309 v32404 v21220 v336\
    43 v29853 v41065 v36207 v42200;v17184 v22372 v19277 v26348 v24993 v28598 v35057 v37324 v20300 \
    v32386 v21209 v33613 v29836 v41001 v36180 v42155;v17177 v22378 v19263 v26340 v25001 v28625 v35\
    050 v37354 v20280 v32376 v21193 v33592 v29827 v41012 v36172 v42143"

/-- The serialization and relabeling witnesses for row 052 from column 000. -/
noncomputable def Row052From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v16074/m2515 v16635/m2442 v17191/m2448 v18\
    779/m2450 v17191/m2525 v18779/m2455 v25009/m2457 v27367/m2460 v17494/m2537 v25260/m2474 v20304\
    /m2481 v28821/m2486 v20304/m2547 v28821/m2497 v29846/m2502 v37423/m2509;v17171/m2440 v22363/m2\
    445 v19271/m2449 v26331/m2451 v24993/m2453 v28608/m2456 v35070/m2458 v37345/m2461 v20287/m246\
    9 v32393/m2477 v21203/m2482 v33622/m2487 v29836/m2492 v41022/m2498 v36196/m2504 v42176/m2510;v\
    17191/m2440 v22387/m2445 v19285/m2449 v26364/m2451 v25010/m2453 v28650/m2456 v35079/m2458 v373\
    86/m2461 v20304/m2469 v32413/m2477 v21226/m2482 v33654/m2487 v29847/m2492 v41061/m2498 v36213/\
    m2504 v42221/m2510;v17195/m2440 v22390/m2445 v19288/m2522 v26366/m2451 v25014/m2453 v28652/m24\
    56 v35081/m2529 v37387/m2461 v20309/m2469 v32404/m2477 v21220/m2482 v33643/m2487 v29853/m2493 \
    v41065/m2498 v36207/m2504 v42200/m2510;v17184/m2441 v22372/m2446 v19277/m2522 v26348/m2451 v24\
    993/m2454 v28598/m2456 v35057/m2529 v37324/m2461 v20300/m2470 v32386/m2478 v21209/m2544 v33613\
    /m2487 v29836/m2493 v41001/m2498 v36180/m2550 v42155/m2510;v17177/m2440 v22378/m2445 v19263/m2\
    522 v26340/m2451 v25001/m2454 v28625/m2456 v35050/m2529 v37354/m2461 v20280/m2469 v32376/m247\
    7 v21193/m2544 v33592/m2487 v29827/m2493 v41012/m2498 v36172/m2550 v42143/m2510"

/-- The block column at an offset from column 000 in row 052. -/
noncomputable def Row052From000Column (j : Fin 58) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- Check the stored gluing witness at an offset in row 052 from column 000. -/
def Row052From000Test (j : Fin 58) : Bool :=
    treeMaskGluingCellOK block root (blockIndex 52) (Row052From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row052From000Witnesses[j.val]?.getD []) (Row052From000[j.val]?.getD ([], [])).1

/-- The replay condition for the selected cell in row 052 from column 000. -/
abbrev Row052From000Claim (j : Fin 58) : Prop := Row052From000Test j = true

theorem Row052From000Tail : ∀ j : Fin 6, Row052From000Claim (indexAfter (n := 58) 52 j) := by
  exact RowCheck000325.sound (fun j : Fin 6 => Row052From000Test (indexAfter (n := 58) 52 j))
    (by checked_rfl)

theorem Row052From000Check : ∀ j : Fin 58, 52 ≤ j.val + 0 → Row052From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 52) Row052From000Tail j hupper


theorem Row052From000OK (j : Fin 58) (hupper : 52 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 52).val] = some F ∧
      decodeFlag root block.flags[(Row052From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row052From000[j.val]?.getD ([], [])).1 :=
  treeMaskGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row052From000Check j hupper)



/-- The pattern keys and flag relabelings for row 053 starting at column 000. -/
noncomputable def Row053From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v19952 v23803 v27965 v33440 v27965 v3344\
    0 v41143 v41924 v23837 v44823 v33674 v45171 v33674 v45171 v42236 v46600;v19955 v23806 v27970 v\
    33445 v27970 v33445 v41144 v41925 v23840 v44827 v33678 v45177 v33678 v45177 v42238 v46602;v199\
    56 v23807 v27971 v33446 v27972 v33447 v41145 v41926 v23842 v44826 v33681 v45176 v33684 v45178 \
    v42241 v46601;v19953 v23804 v27968 v33442 v27966 v33441 v41146 v41927 v23839 v44825 v33677 v45\
    174 v33676 v45173 v42237 v46604;v19954 v23805 v27967 v33443 v27969 v33444 v41147 v41928 v2383\
    8 v44824 v33663 v45172 v33675 v45175 v42225 v46607"

/-- The serialization and relabeling witnesses for row 053 from column 000. -/
noncomputable def Row053From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v19952/m2516 v23803/m2519 v27965/m2523 v3\
    3440/m2524 v27965/m2526 v33440/m2527 v41143/m2531 v41924/m2534 v23837/m2538 v44823/m2541 v3367\
    4/m2545 v45171/m2546 v33674/m2548 v45171/m2549 v42236/m2551 v46600/m2555;v19955/m2516 v23806/m\
    2519 v27970/m2523 v33445/m2524 v27970/m2526 v33445/m2527 v41144/m2531 v41925/m2534 v23840/m253\
    8 v44827/m2541 v33678/m2545 v45177/m2546 v33678/m2548 v45177/m2549 v42238/m2551 v46602/m2555;v\
    19956/m2517 v23807/m2520 v27971/m2523 v33446/m2524 v27972/m2526 v33447/m2527 v41145/m2531 v419\
    26/m2534 v23842/m2539 v44826/m2542 v33681/m2545 v45176/m2546 v33684/m2548 v45178/m2549 v42241/\
    m2552 v46601/m2555;v19953/m2518 v23804/m2521 v27968/m2523 v33442/m2524 v27966/m2526 v33441/m25\
    27 v41146/m2531 v41927/m2534 v23839/m2540 v44825/m2543 v33677/m2545 v45174/m2546 v33676/m2548 \
    v45173/m2549 v42237/m2552 v46604/m2555;v19954/m2517 v23805/m2520 v27967/m2523 v33443/m2524 v27\
    969/m2526 v33444/m2527 v41147/m2531 v41928/m2534 v23838/m2539 v44824/m2542 v33663/m2545 v45172\
    /m2546 v33675/m2548 v45175/m2549 v42225/m2552 v46607/m2555"

/-- The block column at an offset from column 000 in row 053. -/
noncomputable def Row053From000Column (j : Fin 58) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- Check the stored gluing witness at an offset in row 053 from column 000. -/
def Row053From000Test (j : Fin 58) : Bool :=
    treeMaskGluingCellOK block root (blockIndex 53) (Row053From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row053From000Witnesses[j.val]?.getD []) (Row053From000[j.val]?.getD ([], [])).1

/-- The replay condition for the selected cell in row 053 from column 000. -/
abbrev Row053From000Claim (j : Fin 58) : Prop := Row053From000Test j = true

theorem Row053From000Tail : ∀ j : Fin 5, Row053From000Claim (indexAfter (n := 58) 53 j) := by
  exact RowCheck000325.sound (fun j : Fin 5 => Row053From000Test (indexAfter (n := 58) 53 j))
    (by checked_rfl)

theorem Row053From000Check : ∀ j : Fin 58, 53 ≤ j.val + 0 → Row053From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 53) Row053From000Tail j hupper


theorem Row053From000OK (j : Fin 58) (hupper : 53 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 53).val] = some F ∧
      decodeFlag root block.flags[(Row053From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row053From000[j.val]?.getD ([], [])).1 :=
  treeMaskGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row053From000Check j hupper)

end EN.Certificate.ReplayGluingRows.Block020.Rows048From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block020.Rows048From000

open EN.Certificate.ReplayGluingRows.Block020



/-- The pattern keys and flag relabelings for row 054 starting at column 000. -/
noncomputable def Row054From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v19971 v23825 v28010 v33490 v28010 v3349\
    0 v41150 v41932 v23859 v44854 v33712 v45234 v33712 v45234 v42253 v46622;v19972 v23826 v28011 v\
    33491 v28012 v33492 v41151 v41933 v23861 v44849 v33715 v45227 v33718 v45235 v42256 v46611;v199\
    61 v23813 v27997 v33466 v27980 v33456 v41152 v41934 v23854 v44843 v33705 v45210 v33697 v45200 \
    v42245 v46624;v19967 v23820 v27989 v33475 v28004 v33483 v41153 v41935 v23847 v44835 v33667 v45\
    189 v33688 v45219 v42228 v46627"

/-- The serialization and relabeling witnesses for row 054 from column 000. -/
noncomputable def Row054From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v19971/m2516 v23825/m2519 v28010/m2523 v\
    33490/m2524 v28010/m2526 v33490/m2527 v41150/m2531 v41932/m2534 v23859/m2538 v44854/m2541 v337\
    12/m2545 v45234/m2546 v33712/m2548 v45234/m2549 v42253/m2551 v46622/m2555;v19972/m2517 v23826/\
    m2520 v28011/m2523 v33491/m2524 v28012/m2526 v33492/m2527 v41151/m2531 v41933/m2534 v23861/m25\
    39 v44849/m2542 v33715/m2545 v45227/m2546 v33718/m2548 v45235/m2549 v42256/m2552 v46611/m2555;\
    v19961/m2518 v23813/m2521 v27997/m2523 v33466/m2524 v27980/m2526 v33456/m2527 v41152/m2531 v41\
    934/m2534 v23854/m2540 v44843/m2543 v33705/m2545 v45210/m2546 v33697/m2548 v45200/m2549 v42245\
    /m2552 v46624/m2555;v19967/m2517 v23820/m2520 v27989/m2523 v33475/m2524 v28004/m2526 v33483/m2\
    527 v41153/m2531 v41935/m2534 v23847/m2539 v44835/m2542 v33667/m2545 v45189/m2546 v33688/m254\
    8 v45219/m2549 v42228/m2552 v46627/m2555"

/-- The block column at an offset from column 000 in row 054. -/
noncomputable def Row054From000Column (j : Fin 58) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- Check the stored gluing witness at an offset in row 054 from column 000. -/
def Row054From000Test (j : Fin 58) : Bool :=
    treeMaskGluingCellOK block root (blockIndex 54) (Row054From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row054From000Witnesses[j.val]?.getD []) (Row054From000[j.val]?.getD ([], [])).1

/-- The replay condition for the selected cell in row 054 from column 000. -/
abbrev Row054From000Claim (j : Fin 58) : Prop := Row054From000Test j = true

theorem Row054From000Tail : ∀ j : Fin 4, Row054From000Claim (indexAfter (n := 58) 54 j) := by
  exact RowCheck000325.sound (fun j : Fin 4 => Row054From000Test (indexAfter (n := 58) 54 j))
    (by checked_rfl)

theorem Row054From000Check : ∀ j : Fin 58, 54 ≤ j.val + 0 → Row054From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 54) Row054From000Tail j hupper


theorem Row054From000OK (j : Fin 58) (hupper : 54 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 54).val] = some F ∧
      decodeFlag root block.flags[(Row054From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row054From000[j.val]?.getD ([], [])).1 :=
  treeMaskGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row054From000Check j hupper)



/-- The pattern keys and flag relabelings for row 055 starting at column 000. -/
noncomputable def Row055From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v19975 v23830 v28017 v33498 v28017 v334\
    98 v41157 v41940 v23868 v44850 v33733 v45228 v33733 v45228 v42270 v46610;v19962 v23814 v27999 \
    v33468 v27981 v33457 v41159 v41942 v23857 v44842 v33711 v45211 v33700 v45199 v42251 v46616;v19\
    969 v23822 v27991 v33477 v28005 v33484 v41161 v41944 v23850 v44836 v33673 v45190 v33691 v4521\
    8 v42234 v46620"

/-- The serialization and relabeling witnesses for row 055 from column 000. -/
noncomputable def Row055From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v19975/m2516 v23830/m2519 v28017/m\
      2523 v33498/m2524 v28017/m2526 v33498/m2527 v41157/m2531 v41940/m2534 v23868/m2538 v4485\
      0/m2541 v33733/m2545 v45228/m2546 v33733/m2548 v45228/m2549 v42270/m2551 v46610/m2555;v1\
      9962/m2518 v23814/m2521 v27999/m2523 v33468/m2524 v27981/m2526 v33457/m2527 v41159/m253\
      0 v41942/m2533 v23857/m2540 v44842/m2543 v33711/m2545 v45211/m2546 v33700/m2548 v45199/m\
      2549 v42251/m2552 v46616/m2554;v19969/m2517 v23822/m2520 v27991/m2523 v33477/m2524 v2800\
      5/m2526 v33484/m2527 v41161/m2530 v41944/m2533 v23850/m2539 v44836/m2542 v33673/m2545 v4\
      5190/m2546 v33691/m2548 v45218/m2549 v42234/m2552 v46620/m2554"

/-- The block column at an offset from column 000 in row 055. -/
noncomputable def Row055From000Column (j : Fin 58) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- Check the stored gluing witness at an offset in row 055 from column 000. -/
def Row055From000Test (j : Fin 58) : Bool :=
    treeMaskGluingCellOK block root (blockIndex 55) (Row055From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row055From000Witnesses[j.val]?.getD []) (Row055From000[j.val]?.getD ([], [])).1

/-- The replay condition for the selected cell in row 055 from column 000. -/
abbrev Row055From000Claim (j : Fin 58) : Prop := Row055From000Test j = true

theorem Row055From000Tail : ∀ j : Fin 3, Row055From000Claim (indexAfter (n := 58) 55 j) := by
  exact RowCheck000325.sound (fun j : Fin 3 => Row055From000Test (indexAfter (n := 58) 55 j))
    (by checked_rfl)

theorem Row055From000Check : ∀ j : Fin 58, 55 ≤ j.val + 0 → Row055From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 55) Row055From000Tail j hupper


theorem Row055From000OK (j : Fin 58) (hupper : 55 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 55).val] = some F ∧
      decodeFlag root block.flags[(Row055From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row055From000[j.val]?.getD ([], [])).1 :=
  treeMaskGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row055From000Check j hupper)

end EN.Certificate.ReplayGluingRows.Block020.Rows048From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block020.Rows056From000

open EN.Certificate.ReplayGluingRows.Block020



/-- The pattern keys and flag relabelings for row 056 starting at column 000. -/
noncomputable def Row056From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v19959 v23811 v27978 v33453 v27978 v33\
    453 v41167 v41951 v23853 v44841 v33696 v45197 v33696 v45197 v42244 v46638;v19960 v23812 v2797\
    7 v33454 v27996 v33465 v41169 v41953 v23846 v44832 v33665 v45185 v33687 v45208 v42227 v46642"

/-- The serialization and relabeling witnesses for row 056 from column 000. -/
noncomputable def Row056From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v19959/m2516 v23811/m2519 v27978/m252\
    3 v33453/m2524 v27978/m2526 v33453/m2527 v41167/m2531 v41951/m2534 v23853/m2538 v44841/m2541 v\
    33696/m2545 v45197/m2546 v33696/m2548 v45197/m2549 v42244/m2551 v46638/m2555;v19960/m2517 v238\
    12/m2520 v27977/m2523 v33454/m2524 v27996/m2526 v33465/m2527 v41169/m2530 v41953/m2533 v23846/\
    m2539 v44832/m2542 v33665/m2545 v45185/m2546 v33687/m2548 v45208/m2549 v42227/m2552 v46642/m25\
    54"

/-- The block column at an offset from column 000 in row 056. -/
noncomputable def Row056From000Column (j : Fin 58) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- Check the stored gluing witness at an offset in row 056 from column 000. -/
def Row056From000Test (j : Fin 58) : Bool :=
    treeMaskGluingCellOK block root (blockIndex 56) (Row056From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row056From000Witnesses[j.val]?.getD []) (Row056From000[j.val]?.getD ([], [])).1

/-- The replay condition for the selected cell in row 056 from column 000. -/
abbrev Row056From000Claim (j : Fin 58) : Prop := Row056From000Test j = true

theorem Row056From000Tail : ∀ j : Fin 2, Row056From000Claim (indexAfter (n := 58) 56 j) := by
  exact RowCheck000325.sound (fun j : Fin 2 => Row056From000Test (indexAfter (n := 58) 56 j))
    (by checked_rfl)

theorem Row056From000Check : ∀ j : Fin 58, 56 ≤ j.val + 0 → Row056From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 56) Row056From000Tail j hupper


theorem Row056From000OK (j : Fin 58) (hupper : 56 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 56).val] = some F ∧
      decodeFlag root block.flags[(Row056From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row056From000[j.val]?.getD ([], [])).1 :=
  treeMaskGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row056From000Check j hupper)



/-- The pattern keys and flag relabelings for row 057 starting at column 000. -/
noncomputable def Row057From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v19966 v23819 v27988 v33474 v27988 v3\
    3474 v41175 v41960 v23845 v44833 v33664 v45187 v33664 v45187 v42224 v46657"

/-- The serialization and relabeling witnesses for row 057 from column 000. -/
noncomputable def Row057From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v19966/m2516 v23819/m2519 v27988/m252\
    3 v33474/m2524 v27988/m2526 v33474/m2527 v41175/m2531 v41960/m2534 v23845/m2538 v44833/m2541 v\
    33664/m2545 v45187/m2546 v33664/m2548 v45187/m2549 v42224/m2551 v46657/m2555"

/-- The block column at an offset from column 000 in row 057. -/
noncomputable def Row057From000Column (j : Fin 58) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- Check the stored gluing witness at an offset in row 057 from column 000. -/
def Row057From000Test (j : Fin 58) : Bool :=
    treeMaskGluingCellOK block root (blockIndex 57) (Row057From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row057From000Witnesses[j.val]?.getD []) (Row057From000[j.val]?.getD ([], [])).1

/-- The replay condition for the selected cell in row 057 from column 000. -/
abbrev Row057From000Claim (j : Fin 58) : Prop := Row057From000Test j = true

theorem Row057From000Tail : ∀ j : Fin 1, Row057From000Claim (indexAfter (n := 58) 57 j) := by
  exact RowCheck000325.sound (fun j : Fin 1 => Row057From000Test (indexAfter (n := 58) 57 j))
    (by checked_rfl)

theorem Row057From000Check : ∀ j : Fin 58, 57 ≤ j.val + 0 → Row057From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 57) Row057From000Tail j hupper


theorem Row057From000OK (j : Fin 58) (hupper : 57 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 57).val] = some F ∧
      decodeFlag root block.flags[(Row057From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row057From000[j.val]?.getD ([], [])).1 :=
  treeMaskGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row057From000Check j hupper)

end EN.Certificate.ReplayGluingRows.Block020.Rows056From000
end
end
end
