/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568Header
public import LeanPool.SunFourSquareCubic.A273568Block16
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Heads16 -/

@[expose] public section

namespace Sun273568.Batch
/-- Packed bitset 0 in the heads16 certificate. -/
noncomputable def certificateHeads16Mask0 : Nat := sunMask% [
  "z23/4z93/8z325/4z21/800000004z54/1z574/4z194/4z213/8z149/8z149/8z126/2z89/2z18/"]

/-- Packed bitset 1 in the heads16 certificate. -/
noncomputable def certificateHeads16Mask1 : Nat := sunMask% [
  "z98/1z247/4z250/2z202/8z299/8z257/1z44/1z89/1z18/2z172/8z325/4z36/"]

/-- Packed bitset 2 in the heads16 certificate. -/
noncomputable def certificateHeads16Mask2 : Nat := sunMask% [
  "z175/4z40/2z603/4z55/2z318/4z108/8z21/2z52/8z130/4z70/2z100/1z333/2z31/"]

/-- Packed bitset 3 in the heads16 certificate. -/
noncomputable def certificateHeads16Mask3 : Nat := sunMask% [
  "z255/8z163/4z161/4z250/2z160/1z209/1z63/2z70/1z82/4z216/1z63/2z217/8z127/"]

/-- Packed bitset 4 in the heads16 certificate. -/
noncomputable def certificateHeads16Mask4 : Nat := sunMask% [
  "z115/2z138/4z216/1z142/4z44/4z25/2z127/8z227/8z116/8z152/1z131/8z224/8z92/1z48/2z153/4",
  "z63/8z19/"]

/-- Packed bitset 5 in the heads16 certificate. -/
noncomputable def certificateHeads16Mask5 : Nat := sunMask% [
  "z79/8z197/1z191/8z44/8z62/1z108/2z298/1z292/4z141/1z353/8z141/2z131/"]

/-- Packed bitset 6 in the heads16 certificate. -/
noncomputable def certificateHeads16Mask6 : Nat := sunMask% [
  "000000001z457/4z261/1z310/4z90/8z107/1z52/4z92/4z56/4z235/2z59/2z284/2z25/"]

/-- Packed bitset 7 in the heads16 certificate. -/
noncomputable def certificateHeads16Mask7 : Nat := sunMask% [
  "z269/8z216/2z67/8z159/2z108/4z56/4z40/2z385/1z292/4z224/4z130/2z91/"]

/-- Packed bitset 8 in the heads16 certificate. -/
noncomputable def certificateHeads16Mask8 : Nat := sunMask% [
  "000004z14/4z441/10002z254/2z153/4z216/1z63/2z73/1z420/2z93/4z130/2z171/"]

/-- Packed bitset 9 in the heads16 certificate. -/
noncomputable def certificateHeads16Mask9 : Nat := sunMask% [
  "z183/8z216/2z505/8z254/1z232/4z123/8z160/4z10/2z130/1z41/8z89/8z94/"]

/-- Packed bitset 10 in the heads16 certificate. -/
noncomputable def certificateHeads16Mask10 : Nat := sunMask% [
  "z50/8z44/8z107/1z63/2z44/2z172/8z189/2z26/2z265/8z141/2z495/4z344/4z96/"]

/-- Packed bitset 11 in the heads16 certificate. -/
noncomputable def certificateHeads16Mask11 : Nat := sunMask% [
  "z52/8z107/1z78/2z70/1z168/2z258/4z134/4z18/8z107/1z247/4z141/1z183/2z317/2z155/"]

/-- Packed bitset 12 in the heads16 certificate. -/
noncomputable def certificateHeads16Mask12 : Nat := sunMask% [
  "z264/8z32/8z74/1z104/1z479/1z127/4z171/1z126/2z217/1z41/8z44/8z107/1z63/2z186/"]

/-- Packed bitset 13 in the heads16 certificate. -/
noncomputable def certificateHeads16Mask13 : Nat := sunMask% [
  "z360/4z138/8z74/8z141/2z228/4z138/8z404/8z92/1z123/2z85/8z44/1z210/"]

/-- Packed bitset 14 in the heads16 certificate. -/
noncomputable def certificateHeads16Mask14 : Nat := sunMask% [
  "z508/1z86/8z51/2z622/8z89/8z17/1z108/2z63/4z370/2z63/40000001z11/8z42/"]

/-- Packed bitset 15 in the heads16 certificate. -/
noncomputable def certificateHeads16Mask15 : Nat := sunMask% [
  "z113/1z292/4z366/1z86/8z55/4z284/4z130/2z85/8z41/8z163/4z161/4z108/8z152/"]

/-- Packed bitset 16 in the heads16 certificate. -/
noncomputable def certificateHeads16Mask16 : Nat := sunMask% [
  "z320/2z172/8z50/1z293/8z125/100004z299/4z51/8z56/8z29/8z201/2z59/2z374/200"]

/-- Packed bitset 17 in the heads16 certificate. -/
noncomputable def certificateHeads16Mask17 : Nat := sunMask% [
  "z30/8z284/8z291/2z217/8z65/1z71/8z348/2z164/2z44/2z172/8z44/8z216/2z90/"]

/-- Packed bitset 18 in the heads16 certificate. -/
noncomputable def certificateHeads16Mask18 : Nat := sunMask% [
  "z34/4z164/4z51/8z44/1z509/1z262/4z302/4z86/4z216/1z44/1z63/2z108/4z126/1z26/"]

/-- Packed bitset 19 in the heads16 certificate. -/
noncomputable def certificateHeads16Mask19 : Nat := sunMask% [
  "z322/4z14/4z74/4z351/8z217/4z40/2z25/1z18/2z44/2z63/4z63/8z261/2z108/4z63/8z92/8z262/4",
  "z14/4"]

/-- Packed bitset 20 in the heads16 certificate. -/
noncomputable def certificateHeads16Mask20 : Nat := sunMask% [
  "z125/2z123/4z156/1z217/4z400/2z78/40000001z224/1z123/2z78/4z84/1z90/2z172/8z85/4z63/80",
  "00000000"]

/-- Packed bitset 21 in the heads16 certificate. -/
noncomputable def certificateHeads16Mask21 : Nat := sunMask% [
  "z33/1z92/1z206/1z74/1z142/4z284/4z70/2z14/2z892/80000002z142/8z82/"]

/-- Packed bitset 22 in the heads16 certificate. -/
noncomputable def certificateHeads16Mask22 : Nat := sunMask% [
  "z309/8z44/8z85/4z55/2z202/8z509/8z156/2z44/2z63/4z108/8z62/1z262/4z137/"]

/-- Packed bitset 23 in the heads16 certificate. -/
noncomputable def certificateHeads16Mask23 : Nat := sunMask% [
  "z278/4z160/2z209/2z89/2z63/4z389/4z63/8z44/8z62/1z18/2z550/100000004z104/"]

/-- Packed bitset 24 in the heads16 certificate. -/
noncomputable def certificateHeads16Mask24 : Nat := sunMask% [
  "z14/2z224/2z209/2z202/8z59/8z62/1z164/8z269/1z22/4z216/8z116/8z10/4z130/2z338/"]

/-- Packed bitset 25 in the heads16 certificate. -/
noncomputable def certificateHeads16Mask25 : Nat := sunMask% [
  "z23/2z108/4z108/8z51/200000008z434/8z55/4z456/1z262/4z141/1z156/2z127/1z108/"]

/-- Packed bitset 26 in the heads16 certificate. -/
noncomputable def certificateHeads16Mask26 : Nat := sunMask% [
  "z174/8z700/4z62/4z120/8z77/1z63/2z29/2z340/1z63/2z67/8z66/2z18/4z130/2z85/1z40/"]

/-- Packed bitset 27 in the heads16 certificate. -/
noncomputable def certificateHeads16Mask27 : Nat := sunMask% [
  "z422/8z141/2z119/200000008z381/2z44/2z134/2z70/1z11/8z171/2z108/4z153/8z212/1z62/"]

/-- Packed bitset 28 in the heads16 certificate. -/
noncomputable def certificateHeads16Mask28 : Nat := sunMask% [
  "z38/1z89/1z108/2z119/2z224/2z28/1z461/1z44/1z131/8z257/1z220/4z318/"]

/-- Packed bitset 29 in the heads16 certificate. -/
noncomputable def certificateHeads16Mask29 : Nat := sunMask% [
  "z20/2z108/4z231/1z86/8z171/2z262/8z107/1z63/2z74/2z223/1z289/4z130/2z272/"]

/-- Packed bitset 30 in the heads16 certificate. -/
noncomputable def certificateHeads16Mask30 : Nat := sunMask% [
  "z40/4z216/1z119/1z227/1z146/1z82/4z74/4z141/8z476/8z223/4z210/8z83/"]

/-- Packed bitset 31 in the heads16 certificate. -/
noncomputable def certificateHeads16Mask31 : Nat := sunMask% [
  "z139/4z29/4z171/1z131/8z122/1z258/2z59/2z223/1z52/4z97/2z108/4z153/8z70/4z51/1z371/"]

/-- Packed bitset 32 in the heads16 certificate. -/
noncomputable def certificateHeads16Mask32 : Nat := sunMask% [
  "z283/8z441/2z55/1z284/1z247/4z36/1z18/2z85/8z37/40000001z86/8z171/2z287/"]

/-- Packed bitset 33 in the heads16 certificate. -/
noncomputable def certificateHeads16Mask33 : Nat := sunMask% [
  "z202/1z187/4z57/10000080000002z172/8z81/2z89/2z82/8z74/8z186/2z85/1z44/1z41/8z216/2z50",
  "6/"]

/-- Packed bitset 34 in the heads16 certificate. -/
noncomputable def certificateHeads16Mask34 : Nat := sunMask% [
  "z132/4z201/1z63/200000008z317/1z407/1z210/2z142/8z59/8z96/2z322/8z81/"]

/-- Packed bitset 35 in the heads16 certificate. -/
noncomputable def certificateHeads16Mask35 : Nat := sunMask% [
  "z494/2z325/1z41/8z50/1z334/4z18/8z152/1z217/4z51/8z78/2z127/8z150/"]

/-- Packed bitset 36 in the heads16 certificate. -/
noncomputable def certificateHeads16Mask36 : Nat := sunMask% [
  "z24/2z378/4z119/4z370/2z138/4z201/1z449/1z59/1z82/4z44/4z159/1z14/"]

/-- Packed bitset 37 in the heads16 certificate. -/
noncomputable def certificateHeads16Mask37 : Nat := sunMask% [
  "z212/2z74/2z442/8z130/4z126/1z322/4z21/1z108/2z52/8z141/2z213/4z196/"]

/-- Packed bitset 38 in the heads16 certificate. -/
noncomputable def certificateHeads16Mask38 : Nat := sunMask% [
  "z209/8z303/2z108/4z63/8z223/4z210/8z51/2z246/4z210/8z59/8z201/2z154/"]

/-- Packed bitset 39 in the heads16 certificate. -/
noncomputable def certificateHeads16Mask39 : Nat := sunMask% [
  "z15/4z291/1z142/4z178/2z97/100000004z70/2z362/2z75/4z10/2z325/1z374/1z74/1000000040000",
  "000"]

/-- Packed bitset 40 in the heads16 certificate. -/
noncomputable def certificateHeads16Mask40 : Nat := sunMask% [
  "000000001z697/4z85/2z273/4z25/2z127/8001z258/2z127/8z182/9z33/2z153/4z63/800"]

/-- Packed bitset 41 in the heads16 certificate. -/
noncomputable def certificateHeads16Mask41 : Nat := sunMask% [
  "0000000008z215/1z195/2z280/1z108/2z51/4z56/4z284/4z14/4z557/4z120/8z148/"]

/-- Packed bitset 42 in the heads16 certificate. -/
noncomputable def certificateHeads16Mask42 : Nat := sunMask% [
  "z48/1z96/2z56/2z137/2z142/1z127/4z149/4z224/4z655/2z343/1z49/4z11/"]

/-- Packed bitset 43 in the heads16 certificate. -/
noncomputable def certificateHeads16Mask43 : Nat := sunMask% [
  "z196/1z304/4z108/8z550/4z100/2z262/8z62/1z21/2z153/4z70/24z44/4z166/"]

/-- Packed bitset 44 in the heads16 certificate. -/
noncomputable def certificateHeads16Mask44 : Nat := sunMask% [
  "z301/4z44/4z171/1z44/1z21/2z109/8z40/4z418/2z18/4z322/2z142/8z291/2z97/8z17/"]

/-- Packed bitset 45 in the heads16 certificate. -/
noncomputable def certificateHeads16Mask45 : Nat := sunMask% [
  "z172/8z44/8z85/4z168/8z126/2z262/8z126/2z25/1z191/8z152/1z63/2z623/"]

/-- Packed bitset 46 in the heads16 certificate. -/
noncomputable def certificateHeads16Mask46 : Nat := sunMask% [
  "z131/4z153/8z295/4z130/2z40/1z44/1z258/2z505/8z141/2z26/2z262/8z52/"]

/-- Packed bitset 47 in the heads16 certificate. -/
noncomputable def certificateHeads16Mask47 : Nat := sunMask% [
  "z137/8z55/4z314/4z130/2z318/4z265/2z44/2z85/8z239/1z63/2z262/8z125/"]

/-- Packed bitset 48 in the heads16 certificate. -/
noncomputable def certificateHeads16Mask48 : Nat := sunMask% [
  "z371/4z62/4z90/8z115/4z348/8z77/1z130/4z45/8z171/2z172/8z130/4z201/1z14/1z109/"]

/-- Packed bitset 49 in the heads16 certificate. -/
noncomputable def certificateHeads16Mask49 : Nat := sunMask% [
  "002z126/4z442/2z404/2z108/4z389/4z24/1z128/8z280/4z74/4z51/1000000000"]

/-- Packed bitset 50 in the heads16 certificate. -/
noncomputable def certificateHeads16Mask50 : Nat := sunMask% [
  "z524/4z70/2z243/4z96/8z86/8z216/2z44/2z63/4z108/8z152/1z145/4z290/"]

/-- Packed bitset 51 in the heads16 certificate. -/
noncomputable def certificateHeads16Mask51 : Nat := sunMask% [
  "z179/4z210/8z92/1z161/8z137/1z74/1z21/2z120/4z171/1z476/8z122/1z172/4z44/4z56/"]

/-- Packed bitset 52 in the heads16 certificate. -/
noncomputable def certificateHeads16Mask52 : Nat := sunMask% [
  "000008z92/1z63/2z198/4z63/8z280/4z216/1z227/1z218/8z130/4z96/8z449/"]

/-- Packed bitset 53 in the heads16 certificate. -/
noncomputable def certificateHeads16Mask53 : Nat := sunMask% [
  "z69/4z10/2z172/8z44/8z216/2z126/4z90/8z171/2z29/2z254/2z528/4z328/"]

/-- Packed bitset 54 in the heads16 certificate. -/
noncomputable def certificateHeads16Mask54 : Nat := sunMask% [
  "z279/8z35/1z34/4z66/1z359/1z142/4z32/4z225/8z130/4z55/2z85/8z116/8z366/2z111/"]

/-- Packed bitset 55 in the heads16 certificate. -/
noncomputable def certificateHeads16Mask55 : Nat := sunMask% [
  "z11/8z215/1z68/8z141/2z48/4z108/8z44/8z62/1z434/1z299/8z269/1z338/"]

/-- Packed bitset 56 in the heads16 certificate. -/
noncomputable def certificateHeads16Mask56 : Nat := sunMask% [
  "z27/8z17/1z153/2z202/8z201/2z205/1z101/8001z543/2z235/1z41/8z84/2z225/"]

/-- Packed bitset 57 in the heads16 certificate. -/
noncomputable def certificateHeads16Mask57 : Nat := sunMask% [
  "z78/4z355/2z284/2z292/8z44/8z84/2z240/4z138/8z194/8z209/8z107/1z12/"]

/-- Packed bitset 58 in the heads16 certificate. -/
noncomputable def certificateHeads16Mask58 : Nat := sunMask% [
  "z286/20004z149/4z21/1z419/8z56/8z44/8z239/8z376/4z56/4z75/8z10/4z183/8z118/"]

/-- Packed bitset 59 in the heads16 certificate. -/
noncomputable def certificateHeads16Mask59 : Nat := sunMask% [
  "z113/4z14/4z14/4z141/1z44/1z63/2z325/1z108/2z277/8z20/1z135/2z497/2z285/"]

/-- Packed bitset 60 in the heads16 certificate. -/
noncomputable def certificateHeads16Mask60 : Nat := sunMask% [
  "z91/1z191/8z317/1z71/8z119/8z10/4z141/1z145/4z56/4z340/2z325/1z108/2z122/"]

/-- Packed bitset 61 in the heads16 certificate. -/
noncomputable def certificateHeads16Mask61 : Nat := sunMask% [
  "2z145/8z119/1z247/4z123/8z137/1z55/4z22/2z85/8z269/1z86/8z107/1z101/8z216/2z130/8z191/"]

/-- Packed bitset 62 in the heads16 certificate. -/
noncomputable def certificateHeads16Mask62 : Nat := sunMask% [
  "z64/1z74/1z187/4z168/8z152/1z187/4z93/8z44/8z126/2z385/1z217/4z108/8z107/1z123/"]

/-- Packed bitset 63 in the heads16 certificate. -/
noncomputable def certificateHeads16Mask63 : Nat := sunMask% [
  "z215/2z262/1z149/1z224/1z427/4z156/1z243/2z100/800000004z62/4z193/"]

/-- Packed bitset 64 in the heads16 certificate. -/
noncomputable def certificateHeads16Mask64 : Nat := sunMask% [
  "z11/4z156/8z127/40000001z164/80002z108/4z149/4z85/2z63/4z407/4z723/1z34/"]

/-- Packed bitset 65 in the heads16 certificate. -/
noncomputable def certificateHeads16Mask65 : Nat := sunMask% [
  "z80/1z32/1z413/8z130/40000001z731/8z107/1z108/2z63/4z261/1z63/2z43/"]

/-- Packed bitset 66 in the heads16 certificate. -/
noncomputable def certificateHeads16Mask66 : Nat := sunMask% [
  "z100/4z44/4z63/8z276/2z292/8z81/2z509/2z130/1z56/8z62/1z74/1z41/8z242/1z11/8z53/"]

/-- Packed bitset 67 in the heads16 certificate. -/
noncomputable def certificateHeads16Mask67 : Nat := sunMask% [
  "z452/2z67/8z156/2z427/8z392/1z21/2z19/8z107/1z239/8z116/8z10/4z31/"]

/-- Packed bitset 68 in the heads16 certificate. -/
noncomputable def certificateHeads16Mask68 : Nat := sunMask% [
  "z355/2z430/1z71/8z10/4z216/1z108/2z22/8z85/4z63/8z95/1z86/1z78/2z63/4z353/"]

/-- Packed bitset 69 in the heads16 certificate. -/
noncomputable def certificateHeads16Mask69 : Nat := sunMask% [
  "000000004z44/4z63/8z257/1z686/8z261/2z250/100000004z55/2z284/2z123/"]

/-- Packed bitset 70 in the heads16 certificate. -/
noncomputable def certificateHeads16Mask70 : Nat := sunMask% [
  "z133/8z126/2z246/48z140/1z202/4z225/8z186/2z85/8z112/4z190/2z179/2z145/1z66/"]

/-- Packed bitset 71 in the heads16 certificate. -/
noncomputable def certificateHeads16Mask71 : Nat := sunMask% [
  "z150/2z588/4z70/2z18/4z224/4z119/4z10/2z82/8z268/4z135/8z25/4z250/200000008z89/"]

/-- Packed bitset 72 in the heads16 certificate. -/
noncomputable def certificateHeads16Mask72 : Nat := sunMask% [
  "z365/4z258/8z85/4z235/2z145/1z175/40001z254/1z44/1z108/2z232/8z77/1z11/8z43/"]

/-- Packed bitset 73 in the heads16 certificate. -/
noncomputable def certificateHeads16Mask73 : Nat := sunMask% [
  "z213/8z299/8z134/8z231/2z14/2z250/1z175/4z356/4z44/4z10/2z52/8z259/"]

/-- Packed bitset 74 in the heads16 certificate. -/
noncomputable def certificateHeads16Mask74 : Nat := sunMask% [
  "z95/8z51/2z149/2z168/4z280/2z59/2z93/4z108/8z62/1z161/8z85/4z186/1z220/4z318/"]

/-- Packed bitset 75 in the heads16 certificate. -/
noncomputable def certificateHeads16Mask75 : Nat := sunMask% [
  "z164/2z217/8z294/2z37/1z446/8z81/2z40/1z258/2z44/2z85/1z86/8z107/1z177/"]

/-- Packed bitset 76 in the heads16 certificate. -/
noncomputable def certificateHeads16Mask76 : Nat := sunMask% [
  "z11/2z172/8z152/1z247/4z186/1z14/1z509/1z116/8z62/1z172/4z344/4z52/"]

/-- Packed bitset 77 in the heads16 certificate. -/
noncomputable def certificateHeads16Mask77 : Nat := sunMask% [
  "z301/4z171/1z74/1z108/2z78/4z63/8z587/1z85/4z37/2z93/4z171/1z44/1z63/2z59/2z100/"]

/-- Packed bitset 78 in the heads16 certificate. -/
noncomputable def certificateHeads16Mask78 : Nat := sunMask% [
  "z182/4z254/4z59/4z93/8z62/8z44/1z498/2z277/8z156/20004z10/2z202/8z141/2z54/"]

/-- Packed bitset 79 in the heads16 certificate. -/
noncomputable def certificateHeads16Mask79 : Nat := sunMask% [
  "z46/2z44/2z127/8z261/2z51/4z120/8z85/4z212/4z420/8z284/8z224/8z163/"]

/-- Packed bitset 80 in the heads16 certificate. -/
noncomputable def certificateHeads16Mask80 : Nat := sunMask% [
  "001z340/4z90/8z126/2z85/8z108/2z149/2z44/2z558/4z100/200000008z92/1z335/"]

/-- Packed bitset 81 in the heads16 certificate. -/
noncomputable def certificateHeads16Mask81 : Nat := sunMask% [
  "z129/8z107/1z303/2z82/8z40/40008z254/8z44/8z130/4z366/1z479/1z100/"]

/-- Packed bitset 82 in the heads16 certificate. -/
noncomputable def certificateHeads16Mask82 : Nat := sunMask% [
  "z35/1z183/2z254/2z258/4z108/8z107/1z172/4z183/8z201/2z82/8z336/2z85/8z32/"]

/-- Packed bitset 83 in the heads16 certificate. -/
noncomputable def certificateHeads16Mask83 : Nat := sunMask% [
  "z80/8z130/4z130/2z63/4z63/8z216/2z153/4z156/8z764/8z44/1z127/4z111/"]

/-- Packed bitset 84 in the heads16 certificate. -/
noncomputable def certificateHeads16Mask84 : Nat := sunMask% [
  "z264/2z154/8z167/8z33/2z445/1z198/2z172/8z130/4z40/2z153/4z21/8z41/8z85/4z132/"]

/-- Packed bitset 85 in the heads16 certificate. -/
noncomputable def certificateHeads16Mask85 : Nat := sunMask% [
  "z122/2z217/1z22/4z171/1z149/1z71/8z10/4z84/1z221/1z127/4z63/8z194/8z314/8z201/2z68/"]

/-- Packed bitset 86 in the heads16 certificate. -/
noncomputable def certificateHeads16Mask86 : Nat := sunMask% [
  "z49/2z101/2z347/2z41/2z142/8z366/2z33/4z108/8z479/8z84/200008z81/2z44/2z108/4z47/"]


/-- Packed coverage mask `mask16y0` for the heads16 case. -/
noncomputable def mask16y0 : Mask :=
  (739, ((((((((sunMask% ["z55/1z224/1z45/2z258/4z516/1z172/4z475/2z213/4z81/1"]) |||
    ((certificateHeads16Mask0 ||| (certificateHeads16Mask1 <<< 8192)) <<< 8192)) ||| ((((sunMask%
    ["z226/8z116/8z62/1z326/8z107/1z22/4z258/8z924/"]) ||| ((sunMask%
    ["z62/4z130/2z40/1z153/2z22/8z1289/8z59/8z155/1z45/2z84/"]) <<< 8192)) |||
    ((certificateHeads16Mask2 ||| ((sunMask%
    ["z352/8z14/8z74/8z81/2z88/8z173/8z62/1z33/2z213/4z426/8z522/"]) <<< 8192)) <<< 16384)) <<<
    24576)) ||| (((certificateHeads16Mask3 ||| (((sunMask%
    ["z53/8z850/4z51/1z11/8z216/2z63/4z108/8z44/8z201/2z355/1z82/4000"]) ||| ((sunMask%
    ["z297/4z89/4z81/1z59/1z202/4z419/4z895/"]) <<< 8192)) <<< 8192)) ||| ((((sunMask%
    ["z61/2z217/8z20/1z225/2z343/1z341/1z97/4z44/4z10/2z550/1z86/8z43/"]) ||| ((sunMask%
    ["z587/8z531/2z430/1z341/8z155/"]) <<< 8192)) ||| (((sunMask%
    ["z741/4z183/8z171/2z539/2z18/4z389/40"]) ||| (certificateHeads16Mask4 <<< 8192)) <<< 16384))
    <<< 24576)) <<< 57344)) ||| (((((sunMask%
    ["z206/8z231/2z10/1z254/1z44/1z172/4z153/8z62/1z908/"]) ||| ((certificateHeads16Mask5 |||
    ((sunMask% ["z15/1z386/8z591/2z44/2z442/8z130/4z141/1z156/2z127/10000000"]) <<< 8192)) <<<
    8192)) ||| (((certificateHeads16Mask6 ||| ((sunMask%
    ["z418/8z374/8z81/2z112/8z77/1z108/2z44/2z498/4z194/4z133/"]) <<< 8192)) ||| (((sunMask%
    ["z471/8z141/2z314/2z55/1z217/4z171/1z326/8z346/"]) ||| (certificateHeads16Mask7 <<< 8192))
    <<< 16384)) <<< 24576)) ||| (((((sunMask% ["z163/1z86/1z217/4z258/8z141/2z1093/1z84/"]) |||
    ((sunMask% ["z60/8z890/1000000008z163/4z11/4z509/4z134/4z126/1z89/1z49/"]) <<< 8192)) |||
    (((sunMask% ["z165/2z246/4z63/1z85/4z120/8z659/8z546/2z22/8z134/"]) ||| ((sunMask%
    ["z12/4z32/4z63/8z29/1z318/2z224/2z194/2z149/2z580/1z438/"]) <<< 8192)) <<< 16384)) |||
    (((certificateHeads16Mask8 ||| ((sunMask% ["z272/8z212/1z217/4z216/1z96/2z1030/"]) <<< 8192))
    ||| (((sunMask% ["z32/2z44/2z532/8z317/1z344/100000004z572/4z193/"]) |||
    (certificateHeads16Mask9 <<< 8192)) <<< 16384)) <<< 32768)) <<< 57344)) <<< 114688)) |||
    ((((((sunMask% ["z367/4z498/8z276/2z183/4z250/2z220/8z206/8z41/"]) ||| (((sunMask%
    ["z149/2z11/2z194/2z85/1z131/8z130/4z78/8z347/1z367/4z51/1z495/"]) ||| ((sunMask%
    ["z68/4z261/1z63/2z370/1z74/1z11/8z486/2z202/8z310/4z194/"]) <<< 8192)) <<< 8192)) |||
    (((certificateHeads16Mask10 ||| ((sunMask% ["z31/1z903/2z512/2z476/200000008z77/80002z32/"])
    <<< 8192)) ||| (((sunMask% ["z88/2z393/4z171/1z262/4z10/2z52/8z149/8z557/1z22/4z194/4z140/"])
    ||| ((sunMask% ["z505/4z171/1z513/20004z558/8z290/100"]) <<< 8192)) <<< 16384)) <<< 24576))
    ||| (((certificateHeads16Mask11 ||| (((sunMask%
    ["z112/20004z126/1z258/2z44/2z22/8z40/4z108/8z602/1z724/"]) ||| ((sunMask%
    ["z158/8z107/1z161/8z426/2z66/4z348/1z453/2z145/8z33/2z142/"]) <<< 8192)) <<< 8192)) |||
    ((((sunMask% ["z248/2z298/1z210/2z59/2z243/4z216/1z56/8z152/1z131/8z215/1z210/"]) |||
    (certificateHeads16Mask12 <<< 8192)) ||| (((sunMask%
    ["z28/4z344/4z194/4z149/4z81/1z498/2z355/1z138/2z253/"]) ||| ((sunMask%
    ["z156/4z36/1z153/2z389/2z44/2z137/2z840/4z286/"]) <<< 8192)) <<< 16384)) <<< 24576)) <<<
    57344)) ||| (((((sunMask% ["z111/1z85/4z348/1z63/2z1437/"]) ||| (((sunMask%
    ["z48/2z400/1z284/1z74/1z434/1z356/8z295/4z150/"]) ||| (certificateHeads16Mask13 <<< 8192))
    <<< 8192)) ||| ((((sunMask% ["z120/1z21/2z892/1z232/4z115/2z40/8z262/4z29/4z325/2000"]) |||
    ((sunMask% ["z65/8z197/1z408/2z85/1z431/8z216/2z127/8z257/1z254/"]) <<< 8192)) |||
    (((sunMask% ["z20/2z108/4z171/1z217/4z44/4z182/4z476/4z100/2z355/1z366/"]) ||| ((sunMask%
    ["z66/8z325/4z108/8z284/8z95/1z413/8z497/1z11/8z70/4z170/"]) <<< 8192)) <<< 16384)) <<<
    24576)) ||| (((((sunMask% ["z47/1z92/1z191/1z528/2z164/2z168/4z156/1z543/2z108/4z42/"]) |||
    ((sunMask% ["z607/8z62/1z71/8z186/2z513/4z153/8z440/1000000000"]) <<< 8192)) ||| (((sunMask%
    ["z45/8z1206/2z130/1z351/2z90/4z66/1z154/"]) ||| ((sunMask%
    ["z23/8z130/4z209/4z89/4z108/80000002z142/8z257/1z108/2z479/2z487/"]) <<< 8192)) <<< 16384))
    ||| ((((sunMask% ["z259/1z149/1z277/4z265/2z250/1z509/1z11/8z171/2z149/"]) ||| ((sunMask%
    ["z132/8z697/4z584/4z108/8z523/"]) <<< 8192)) ||| (((sunMask%
    ["z13/4z223/2z135/4z141/1z644/1z517/4z74/4z141/1z44/1z107/"]) ||| (certificateHeads16Mask14
    <<< 8192)) <<< 16384)) <<< 32768)) <<< 57344)) <<< 114688)) <<< 237568)) ||| (((((((sunMask%
    ["z85/2z115/8z56/8z77/100000004z861/1z761/8z79/"]) ||| (((sunMask%
    ["z453/2z82/8z647/1z254/1z509/1z98/"]) ||| ((sunMask%
    ["z41/2z40/1z10/4z142/2z63/4z1566/1z180/"]) <<< 8192)) <<< 8192)) ||| ((((sunMask%
    ["z435/1z71/8z725/1z79/4z333/8z265/4z134/"]) ||| (certificateHeads16Mask15 <<< 8192)) |||
    ((certificateHeads16Mask16 ||| ((sunMask%
    ["z84/1z427/4z366/1z217/4z126/1z77/1z491/1z130/4z122/"]) <<< 8192)) <<< 16384)) <<< 24576))
    ||| ((((sunMask% ["z145/4z130/2z85/1z74/8z483/2z562/8z246/2z138/4z130/2z46/"]) |||
    (((sunMask% ["z82/8z107/1z153/2z498/4z14/4z72/1z271/4z280/2z563/"]) |||
    (certificateHeads16Mask17 <<< 8192)) <<< 8192)) ||| (((certificateHeads16Mask18 |||
    ((sunMask% ["z361/8z711/2z52/800000020004z130/2z640/1z138/"]) <<< 8192)) ||| (((sunMask%
    ["z252/1z127/4z389/4z216/1z269/1z22/4z93/8z50/1z109/4z246/1z265/"]) ||| ((sunMask%
    ["z703/4z130/2z361/1z56/1z68/8z156/2z44/2z367/8z21/2z133/"]) <<< 8192)) <<< 16384)) <<<
    24576)) <<< 57344)) ||| (((((sunMask%
    ["z81/4z219/1z135/2z22/8z361/4z390/1z29/1z427/4z216/8z41/8001z114/"]) ||| (((sunMask%
    ["z441/1z217/4z354/1z26/1z652/4z44/4z246/1z11/8z49/"]) ||| (certificateHeads16Mask19 <<<
    8192)) <<< 8192)) ||| ((((sunMask% ["z26/2z1147/8z419/8z96/2z356/"]) ||| ((sunMask%
    ["z117/8z25/4z18/8z130/4z1161/1z119/1z63/2z408/"]) <<< 8192)) ||| (((sunMask%
    ["z86/1z615/2z419/2z235/8z119/1z172/4z123/8z272/"]) ||| (certificateHeads16Mask20 <<< 8192))
    <<< 16384)) <<< 24576)) ||| (((((sunMask% ["z796/2z165/4z123/8z130/4z258/8z44/8z62/1z463/"])
    ||| ((sunMask% ["z77/1z96/2z30/4z453/8z407/1z858/2z121/"]) <<< 8192)) ||| (((sunMask%
    ["z310/8z176/8z299/8z223/4z37/2z933/4z10/2z53/"]) ||| (certificateHeads16Mask21 <<< 8192))
    <<< 16384)) ||| ((((sunMask% ["z34/4z144/1z304/4z689/4z81/10002z250/1z434/1z101/"]) |||
    ((sunMask% ["z16/8z985/4z28/2z461/2z89/2z137/2z70/1z135/2z119/"]) <<< 8192)) |||
    ((certificateHeads16Mask22 ||| ((sunMask% ["z125/8z292/4z213/8z130/4z194/4z824/4z261/100"])
    <<< 8192)) <<< 16384)) <<< 32768)) <<< 57344)) <<< 114688)) ||| ((((((sunMask%
    ["z92/2z550/1z33/2z292/8z201/2z299/2z187/8z155/1z101/1z129/"]) ||| (((sunMask%
    ["z74/4z85/2z172/8z1116/2z130/1z22/4z276/1z166/"]) ||| ((sunMask%
    ["z149/1z191/8z81/2z88/8z420/2z108/4z250/2z130/8z262/4z303/8z56/"]) <<< 8192)) <<< 8192)) |||
    ((((sunMask% ["z405/4z141/1z119/1z63/2z29/2z130/1z382/4z44/4z389/4z108/8z228/"]) |||
    (certificateHeads16Mask23 <<< 8192)) ||| (((sunMask% ["z286/4z141/1z419/1z1030/4z168/"]) |||
    ((sunMask% ["z350/2z217/8z80/1z615/2z378/4z403/"]) <<< 8192)) <<< 16384)) <<< 24576)) |||
    (((((sunMask% ["z114/1z127/4z246/8z322/4z715/2z352/8z81/2z84/"]) ||| ((sunMask%
    ["z613/4z37/2z142/8z29/8z644/8z40/4z66/1z22/4z63/8z159/2z223/"]) <<< 8192)) |||
    ((certificateHeads16Mask24 ||| ((sunMask%
    ["z277/2z59/2z10/1z280/4z18/1z108/2z355/1z85/4z97/2z689/2z60/"]) <<< 8192)) <<< 16384)) |||
    ((((sunMask% ["z176/1z236/8z325/4z246/1z686/8z74/8z66/2z149/2z82/"]) |||
    (certificateHeads16Mask25 <<< 8192)) ||| ((certificateHeads16Mask26 |||
    (certificateHeads16Mask27 <<< 8192)) <<< 16384)) <<< 32768)) <<< 57344)) ||| (((((sunMask%
    ["z238/1z142/4z160/2z295/1z59/1z157/4z44/4z63/8z107/1z326/8z447/"]) ||| (((sunMask%
    ["z39/1z413/8z194/8z246/2z412/8z415/4z323/"]) ||| ((sunMask%
    ["z149/1z44/1z172/4z494/4z93/8z171/2z532/8z200/1z185/"]) <<< 8192)) <<< 8192)) |||
    ((((sunMask% ["z22/1z59/1z419/1z356/8z434/8z171/2z78/4z261/1z240/"]) ||| ((sunMask%
    ["z484/2z269/2z228/4z66/1z191/8z419/8z149/8z85/4z149/"]) <<< 8192)) |||
    ((certificateHeads16Mask28 ||| (certificateHeads16Mask29 <<< 8192)) <<< 16384)) <<< 24576))
    ||| (((((sunMask% ["z538/2z377/2z30/4z678/8z84/24z51/8z217/4z65/"]) |||
    (certificateHeads16Mask30 <<< 8192)) ||| (((sunMask%
    ["z82/8z947/1z187/4z74/4z284/4z10/2z130/1z303/2z23/"]) ||| ((sunMask%
    ["z405/8z216/2z217/8z284/8z100/4z344/4z280/2z108/4z86/"]) <<< 8192)) <<< 16384)) |||
    (((certificateHeads16Mask31 ||| ((sunMask% ["z477/4z261/1z498/2z704/2z89/2z14/"]) <<< 8192))
    ||| (((sunMask% ["z102/1z269/8z11/8z44/8z1029/2z45/4z126/1z415/"]) ||| ((sunMask%
    ["z148/4z153/8z434/8z43/4z270/8z85/4z171/1z603/2z133/"]) <<< 8192)) <<< 16384)) <<< 32768))
    <<< 57344)) <<< 122880)) <<< 237568)) <<< 475136)) ||| ((((((((sunMask%
    ["z478/8z86/8z74/8z186/2z633/4z149/4z366/1z69/"]) ||| (((sunMask%
    ["z254/4z119/4z84/1z375/2z108/4z18/8z130/4z366/1z63/2z522/"]) ||| ((sunMask%
    ["z232/4z408/8z149/8z107/1z247/4z10/2z130/1z719/8z38/"]) <<< 8192)) <<< 8192)) |||
    ((((sunMask% ["4z10/20004z321/1z22/4z85/2z332/2z645/4z310/2z130/9z180/"]) ||| ((sunMask%
    ["z327/8z426/2z97/8z692/1z359/1z66/2z75/"]) <<< 8192)) ||| (((sunMask%
    ["z391/4z438/8z404/8z25/4z258/8z347/1z172/4000000"]) ||| (certificateHeads16Mask32 <<< 8192))
    <<< 16384)) <<< 24576)) ||| ((((sunMask%
    ["z272/4z164/4z216/1z44/1z239/1z149/1z108/2z355/1z239/8z101/8z151/"]) ||| (((sunMask%
    ["z122/1z213/2z299/2z44/2z82/8z306/2z29/2z355/1z517/4z72/"]) ||| ((sunMask%
    ["z228/4z89/4z81/1z914/1z85/4z465/8z85/4z51/8z42/"]) <<< 8192)) <<< 8192)) ||| ((((sunMask%
    ["z708/1z314/1z119/1z74/1z281/8z547/"]) ||| ((sunMask%
    ["z83/8z749/8z149/8z295/4z201/1z513/2z52/"]) <<< 8192)) ||| (((sunMask%
    ["z203/2z130/1z71/8z122/1z318/2z412/8z280/4z108/8z17/1z378/"]) ||| ((sunMask%
    ["z162/1z449/1z340/4z135/8z44/8z913/"]) <<< 8192)) <<< 16384)) <<< 24576)) <<< 57344)) |||
    (((((sunMask% ["z28/4z434/4z171/1z588/2z442/8z55/4z324/"]) ||| (((sunMask%
    ["z118/1z63/2z434/2z163/1z345/2z67/8z95/1z401/1z11/8z342/"]) ||| ((sunMask%
    ["z115/2z625/1z584/1z127/4z258/8z115/4z10/2z207/"]) <<< 8192)) <<< 8192)) ||| ((((sunMask%
    ["z611/8z44/8z85/4z85/2z254/2z85/1z716/8z137/1z23/"]) ||| (certificateHeads16Mask33 <<<
    8192)) ||| (((sunMask% ["z53/4z381/1z89/1z63/2z280/1z44/1z63/2z1012/8z55/"]) ||| ((sunMask%
    ["z57/2z359/2z685/1z509/1z356/8z77/"]) <<< 8192)) <<< 16384)) <<< 24576)) ||| (((((sunMask%
    ["z31/800000004z183/8z505/4z258/8z51/2z1007/"]) ||| ((sunMask%
    ["z804/1z273/2z498/4z44/4z108/8z316/"]) <<< 8192)) ||| (((sunMask%
    ["z407/1z633/2z85/1z56/8z201/2z172/8z298/4z45/8z143/"]) ||| ((sunMask%
    ["z115/1z11/8z370/4z130/2z303/4z333/8z254/8z525/"]) <<< 8192)) <<< 16384)) ||| ((((sunMask%
    ["8z261/2z172/8z302/1z22/4z119/4z201/1z63/2z700/1z11/8z141/2z45/"]) ||| ((sunMask%
    ["z90/2z108/4z573/8z516/2z104/2z52/8z89/8z321/2z14/2z172/"]) <<< 8192)) |||
    ((certificateHeads16Mask34 ||| ((sunMask%
    ["z410/40008z107/1z149/1z142/4z284/4z175/2z344/2z73/1z56/1z295/"]) <<< 8192)) <<< 16384)) <<<
    32768)) <<< 57344)) <<< 114688)) ||| ((((((sunMask%
    ["z219/2z385/1z262/4z167/4z303/1z168/2z419/2z14/2z103/"]) ||| (((sunMask%
    ["z235/8z434/8z107/1z44/1z108/2z123/4z775/2z78/4z84/1z51/"]) ||| ((sunMask%
    ["z153/8z107/1z776/8z156/2z88/1z270/2z337/80000002z147/"]) <<< 8192)) <<< 8192)) |||
    ((((sunMask% ["z55/48z186/2z63/4z434/4z238/2z30/4z370/2z201/4z160/200008z296/"]) |||
    ((sunMask% ["z289/8z400/4z33/8z152/1z138/2z513/4z325/2z172/8z18/"]) <<< 8192)) |||
    (((sunMask% ["z19/2z130/8z119/1z434/1z438/2z213/4z216/1z217/4z115/2z138/"]) ||| ((sunMask%
    ["z143/1z71/8z44/8z81/2z562/8z66/2z149/2z108/4z250/2z228/4z336/"]) <<< 8192)) <<< 16384)) <<<
    24576)) ||| ((((sunMask% ["z279/4z216/1z36/2z26/2z44/2z17/2z45/4z654/1z709/4z13/"]) |||
    (((sunMask% ["z216/8z160/4z843/8z25/4z250/2z292/8z224/8z31/"]) ||| ((sunMask%
    ["z231/2z250/1z284/1z1019/8z101/8z158/"]) <<< 8192)) <<< 8192)) |||
    (((certificateHeads16Mask35 ||| ((sunMask%
    ["z52/2z258/4z96/1z341/8z84/2z45/4z433/2z232/8z499/"]) <<< 8192)) ||| (((sunMask%
    ["z214/4z171/1z82/4z261/1z389/1z588/2z337/"]) ||| ((sunMask%
    ["z16/8z44/8z389/8z257/1z160/4z483/1z119/1z356/8z21/2z194/"]) <<< 8192)) <<< 16384)) <<<
    24576)) <<< 57344)) ||| (((((sunMask% ["z1227/1z32/1z289/4z497/"]) |||
    ((certificateHeads16Mask36 ||| (certificateHeads16Mask37 <<< 8192)) <<< 8192)) |||
    ((((sunMask% ["z73/2z484/8z362/1z44/1z82/4z89/4z494/4z159/1z253/"]) |||
    (certificateHeads16Mask38 <<< 8192)) ||| ((certificateHeads16Mask39 ||| ((sunMask%
    ["z282/8z85/4z216/1z487/4z228/8z137/1z607/"]) <<< 8192)) <<< 16384)) <<< 24576)) |||
    ((((certificateHeads16Mask40 ||| ((sunMask%
    ["z208/8z44/8z141/2z712/8z92/1z172/4z108/8z59/8z419/8z84/"]) <<< 8192)) ||| (((sunMask%
    ["z186/8z344/8z84/2z45/4z258/8z587/1z172/4z261/1z93/2000000000"]) ||| ((sunMask%
    ["z209/8z85/4z171/1z44/1z356/8z201/2z419/2z85/8z470/"]) <<< 8192)) <<< 16384)) |||
    ((((sunMask% ["z232/8z385/4z314/4z59/4z486/1z344/1z37/4z184/"]) ||| ((sunMask%
    ["z48/1z273/2z97/8z520/4z603/8z299/8z44/8z157/"]) <<< 8192)) ||| (((sunMask%
    ["z304/4z141/1z63/2z149/2z340/1z434/1z22/4z588/"]) ||| ((sunMask%
    ["z766/8z171/2z66/4z277/2z382/8z144/2z105/4z130/"]) <<< 8192)) <<< 16384)) <<< 32768)) <<<
    57344)) <<< 114688)) <<< 237568)) ||| ((((((certificateHeads16Mask41 ||| (((sunMask%
    ["z249/2z298/1z11/8z284/100000004z471/8z217/4z70/2z14/2z172/8z245/"]) ||| ((sunMask%
    ["z385/8008z438/2z89/2z344/2z100/1z71/8z171/2z82/8z171/2z185/"]) <<< 8192)) <<< 8192)) |||
    ((((sunMask% ["z149/4z362/4z210/8z711/2z190/1z96/2z120/4z203/"]) ||| ((sunMask%
    ["z348/2z202/8z449/8z130/4z137/4z56/4z21/8z127/4z81/1z266/8z221/"]) <<< 8192)) |||
    (((sunMask% ["z176/2z70/1z647/1z128/8z816/2z44/2z161/"]) ||| ((sunMask%
    ["z49/2z262/8z62/1z434/1z299/8z464/1z202/4z254/40008z10/"]) <<< 8192)) <<< 16384)) <<<
    24576)) ||| ((((sunMask% ["z140/8z651/2z1049/2z70/1z101/8z32/"]) ||| (((sunMask%
    ["z774/4z298/2z56/2z558/4z348/8000000000"]) ||| ((sunMask%
    ["z69/1z1166/8z29/8z59/8z81/2z44/2z217/8z62/1z149/1z163/"]) <<< 8192)) <<< 8192)) |||
    ((((sunMask% ["z441/2z253/1z41/1z59/1z93/2z73/1z34/4z171/1z258/2z314/2z301/"]) ||| ((sunMask%
    ["z202/8z81/2z67/8z95/1z53/8z44/8z171/2z487/8z490/4z141/1z207/"]) <<< 8192)) |||
    ((certificateHeads16Mask42 ||| ((sunMask%
    ["z127/4z180/8z440/1z443/8z512/1z130/4z108/1z101/"]) <<< 8192)) <<< 16384)) <<< 24576)) <<<
    57344)) ||| (((((sunMask% ["z121/8z186/2z344/2z164/2z824/2z217/8z44/8z62/1z63/2z14/"]) |||
    (((sunMask% ["z136/2z63/4z426/1z172/40008z212/1z108/2z22/8z257/1z640/"]) ||| ((sunMask%
    ["z253/40000001z521/8z572/1z187/4z14/4z489/"]) <<< 8192)) <<< 8192)) |||
    (((certificateHeads16Mask43 ||| ((sunMask%
    ["z93/8z441/2z115/1z82/4z216/8z119/1z172/4z74/4z494/4z48/8z184/"]) <<< 8192)) ||| (((sunMask%
    ["z198/2z160/1z1128/2z63/4z70/2z254/2z44/2z63/4z10/2z10/1z38/"]) ||| ((sunMask%
    ["z1125/4z81/1z44/1z217/4z63/8z355/4z157/"]) <<< 8192)) <<< 16384)) <<< 24576)) |||
    (((((sunMask% ["z38/4z201/1z776/8z20/1z221/1z191/8z70/4z524/"]) ||| (certificateHeads16Mask44
    <<< 8192)) ||| (((sunMask% ["01z63/2z217/8z216/2z355/1z501/2z45/4z430/2z14/2z70/1z126/"]) |||
    ((sunMask% ["z1194/1z14/1z426/2z411/"]) <<< 8192)) <<< 16384)) ||| ((((sunMask%
    ["z464/8z370/4z108/8z497/1z176/8z107/1z149/1z170/"]) ||| (certificateHeads16Mask45 <<< 8192))
    ||| ((certificateHeads16Mask46 ||| ((sunMask%
    ["z345/2z63/4z651/1z59/1z202/4z310/2z130/8z101/8z29/8z77/1z71/"]) <<< 8192)) <<< 16384)) <<<
    32768)) <<< 57344)) <<< 114688)) ||| ((((((sunMask%
    ["z173/2z839/2z172/8z74/8z351/20004z51/8z56/8z77/1z142/4z10/2z89/"]) ||| (((sunMask%
    ["z290/4z786/1z273/2z370/1z172/4z44/4z107/"]) ||| (certificateHeads16Mask47 <<< 8192)) <<<
    8192)) ||| ((((sunMask% ["z227/2z108/4z351/1z217/4z126/1z659/8z191/8z162/"]) ||| ((sunMask%
    ["z21/1z123/2z89/2z82/8z227/8z70/4z45/8z347/1z142/4z719/4z173/"]) <<< 8192)) ||| (((sunMask%
    ["z82/4z44/4z89/4z81/1z806/8z107/1z85/4z120/8z257/1z368/"]) ||| ((sunMask%
    ["z232/1z202/4z325/2z85/8z333/2z254/200000008z603/"]) <<< 8192)) <<< 16384)) <<< 24576)) |||
    (((((sunMask% ["z330/8z412/4z243/8z190/4z134/4z299/4z216/1z217/"]) ||| ((sunMask%
    ["z49/4z183/1z71/8z317/1z382/4z153/8z107/1z667/4z111/"]) <<< 8192)) ||| (((sunMask%
    ["z380/2z130/1z476/8z216/2z805/1z36/"]) ||| ((sunMask%
    ["z189/1z194/1z63/2z674/2z97/8z400/4z425/"]) <<< 8192)) <<< 16384)) ||| ((((sunMask%
    ["z190/4z51/1z494/8z22/4z81/1z347/1z225/2z187/8z443/"]) ||| ((sunMask%
    ["z652/8z182/1z314/1z161/8z81/2z217/8z115/4z134/4z93/8z62/1z27/"]) <<< 8192)) |||
    ((certificateHeads16Mask48 ||| ((sunMask%
    ["z188/8z85/4z340/2z89/2z82/8z44/8z29/8z186/2z172/8z602/1z221/"]) <<< 8192)) <<< 16384)) <<<
    32768)) <<< 57344)) ||| (((((sunMask%
    ["z169/1z209/1z22/4z85/2z108/4z516/1z137/1z142/4z288/1z363/"]) ||| (((sunMask%
    ["z905/4z314/4z291/1z11/8z141/2z66/4z135/8z178/"]) ||| ((sunMask%
    ["z23/1z926/1z251/8z212/1z232/4z280/2z44/2z73/"]) <<< 8192)) <<< 8192)) |||
    (((certificateHeads16Mask49 ||| (certificateHeads16Mask50 <<< 8192)) ||| (((sunMask%
    ["z14/1z11/8z152/1z217/4z198/8z190/4z44/4z171/1z161/8z497/1z383/"]) ||| ((sunMask%
    ["z74/200008z70/4z10/2z217/8z257/1z142/4z775/2z374/2z116/"]) <<< 8192)) <<< 16384)) <<<
    24576)) ||| (((((sunMask% ["z98/4z1090/2z25/1z341/8z201/2z288/"]) ||| ((sunMask%
    ["z31/4z1079/4z21/1z59/1z48/2z10/1z131/8z651/2z10/"]) <<< 8192)) ||| (((sunMask%
    ["z823/8z179/8z254/8z261/2z73/1z56/1z41/8z354/"]) ||| ((sunMask%
    ["z291/8z21/2z273/4z44/4z302/4z131/4z933/8z46/"]) <<< 8192)) <<< 16384)) ||| ((((sunMask%
    ["z396/2z85/80002z127/8z171/2z44/2z63/4z891/8z260/"]) ||| ((sunMask%
    ["z74/2z478/1z180/2z284/2z163/1z225/2z44/2z593/"]) <<< 8192)) ||| ((certificateHeads16Mask51
    ||| (0x4000000000000000000000000000000000000000000000 <<< 8192)) <<< 16384)) <<< 32768)) <<<
    57344)) <<< 122880)) <<< 237568)) <<< 475136)) <<< 958464)))


theorem cm16y0 : cover 16 b16x0 11 0 = mask16y0 := by decide +kernel

/-- Packed coverage mask `mask16y1` for the heads16 case. -/
noncomputable def mask16y1 : Mask :=
  (1909954, ((((((((sunMask% ["z547/8z160/48z186/2z224/2z490/1z59/1z156/2z217/1"]) ||| ((sunMask%
    ["z473/4z644/4z44/4z213/8z152/1z281/8z126/2z108/"]) <<< 8192)) ||| ((certificateHeads16Mask52
    ||| ((certificateHeads16Mask53 ||| ((sunMask%
    ["z62/4z73/2z259/8z148/4z75/8z775/4z201/1z232/4z201/1z13/"]) <<< 8192)) <<< 8192)) <<<
    16384)) ||| ((((sunMask% ["z385/4z156/1z142/4z201/1z123/2z104/2z648/4z282/"]) ||| ((sunMask%
    ["z577/8z216/2z427/8z62/1z26/8z81/2z434/2z218/"]) <<< 8192)) ||| (((sunMask%
    ["z255/8z512/1z85/4z120/8z141/2z172/8z73/4z56/4z144/1z481/"]) ||| (((sunMask%
    ["z405/2z127/8z29/8z77/1z108/2z63/4z958/2z270/4000"]) ||| ((sunMask%
    ["z188/2z108/4z171/1z74/1z344/8z483/2z96/4z401/4z175/"]) <<< 8192)) <<< 8192)) <<< 16384))
    <<< 40960)) ||| ((((certificateHeads16Mask54 ||| ((sunMask%
    ["z680/1z262/4z108/8z576/20004z40/2z89/2z127/8z155/"]) <<< 8192)) ||| (((sunMask%
    ["z486/4z145/2z108/40000001z167/1z413/8z130/4z309/1200000008z267/"]) ||| (((sunMask%
    ["z123/8z100/4z543/8z44/8z344/8z654/2z234/"]) ||| (certificateHeads16Mask55 <<< 8192)) <<<
    8192)) <<< 16384)) ||| ((((sunMask% ["z79/8z760/4z423/8z10/4z498/8z152/1z48/2z71/"]) |||
    (certificateHeads16Mask56 <<< 8192)) ||| (((sunMask%
    ["z151/4z659/4z81/1z55/4z135/8z25/4z699/1z236/"]) ||| (((sunMask%
    ["z13/8z149/8z325/4z426/1z303/2z217/8z62/1z127/4z418/"]) ||| ((sunMask%
    ["z332/4z216/1z85/4z45/8z159/2z484/8z374/8z88/4z257/"]) <<< 8192)) <<< 8192)) <<< 16384)) <<<
    40960)) <<< 81920)) ||| ((((((sunMask%
    ["z96/2z325/1z63/2z44/2z63/4z18/8z272/1z448/4z488/4z10/2z211/"]) |||
    (certificateHeads16Mask57 <<< 8192)) ||| (((sunMask%
    ["z67/2z633/4z258/8z512/1z89/1z381/2z102/"]) ||| (((sunMask%
    ["z71/1z1338/2z127/8z89/8z419/"]) ||| ((sunMask%
    ["z53/2z344/2z258/4z81/1z217/4z44/4z108/8z62/1z434/1z52/4z385/"]) <<< 8192)) <<< 8192)) <<<
    16384)) ||| (((certificateHeads16Mask58 ||| ((sunMask%
    ["z343/4z141/1z92/1z263/8z383/1z237/2z97/8z70/4z414/"]) <<< 8192)) ||| (((sunMask%
    ["z125/2z277/1z596/8z440/8z184/4z81/1z217/4z29/4z91/"]) ||| (((sunMask%
    ["z741/1z712/4z63/8z62/1z63/2z370/1z31/"]) ||| ((sunMask%
    ["z367/4z63/8z29/8z430/4z258/8z85/4z340/2z419/2z49/"]) <<< 8192)) <<< 8192)) <<< 16384)) <<<
    40960)) ||| (((((sunMask% ["z566/2z130/1z172/4z85/2z258/4z764/4z67/"]) |||
    (certificateHeads16Mask59 <<< 8192)) ||| (((sunMask%
    ["z466/4z344/4z96/1z607/4z426/1z85/40001z14/"]) ||| ((certificateHeads16Mask60 ||| ((sunMask%
    ["z88/2z250/1z142/4z509/4z351/1z82/4z620/"]) <<< 8192)) <<< 8192)) <<< 16384)) |||
    ((((sunMask% ["z179/8z141/2z175/1z258/2z134/2z18/4z73/2z142/1z63/2z573/4z282/"]) |||
    ((sunMask% ["z48/4z254/4z163/2z63/4z206/4z396/8z254/1z371/8z285/"]) <<< 8192)) |||
    (((sunMask% ["z112/2z51/4z56/4z63/8z298/4z288/1z131/8z509/8z532/"]) |||
    ((certificateHeads16Mask61 ||| (certificateHeads16Mask62 <<< 8192)) <<< 8192)) <<< 16384))
    <<< 40960)) <<< 81920)) <<< 163840)) ||| (((((((sunMask%
    ["z16/2z156/4z355/2z160/12z1120/1z217/4z17/"]) ||| ((sunMask%
    ["z155/1z341/8z302/1z217/4z280/2z704/2z43/"]) <<< 8192)) ||| ((certificateHeads16Mask63 |||
    (((sunMask% ["z111/1z63/2z569/200000008z162/2z346/8z182/1z381/2z131/2z87/"]) ||| ((sunMask%
    ["z116/8z182/1z78/2z179/2z513/4z63/8z160/4z426/1z172/4z119/4z30/"]) <<< 8192)) <<< 8192)) <<<
    16384)) ||| ((((sunMask% ["z367/1z74/1z611/8z89/8z62/1z63/2z253/1z180/2z341/"]) |||
    ((sunMask% ["z57/8z632/1z86/8z55/4z374/4z216/1z622/"]) <<< 8192)) ||| (((sunMask%
    ["z65/8z81/2z44/2z344/2z96/4z558/8z281/8z194/8z89/8z287/"]) ||| (((sunMask%
    ["z20/2z238/1z150/2z108/4z355/2z805/1z131/8z119/8z114/"]) ||| ((sunMask%
    ["z66/8z370/4z216/1z558/2z441/4z258/1z133/"]) <<< 8192)) <<< 8192)) <<< 16384)) <<< 40960))
    ||| (((((sunMask% ["z482/1z633/2z89/2z137/2z161/2z108/4z355/2z76/"]) ||| ((sunMask%
    ["z29/2z142/8z32/8z116/8z167/1z251/8z291/2z1013/"]) <<< 8192)) ||| ((certificateHeads16Mask64
    ||| (((sunMask% ["z60/2z217/8z85/4z63/8z10/4z141/1z123/2z89/2z344/2z775/1z78/2z52/"]) |||
    ((sunMask% ["z1204/1z74/1z62/1z199/4z171/1z262/40008z59/8000000"]) <<< 8192)) <<< 8192)) <<<
    16384)) ||| ((((sunMask% ["z117/1z86/8z891/2z427/8z246/2z142/8z44/8z62/1z18/2000000"]) |||
    (certificateHeads16Mask65 <<< 8192)) ||| (((sunMask%
    ["z219/4z135/8z434/8z134/8z81/2z217/8z494/8z92/1z234/"]) ||| (((sunMask%
    ["z36/1z257/1z41/1z217/40000000001z71/8z71/8z280/4z284/4z100/2z672/"]) ||| ((sunMask%
    ["z168/2z149/2z44/2z1334/2z194/2z55/1z98/"]) <<< 8192)) <<< 8192)) <<< 16384)) <<< 40960))
    <<< 81920)) ||| ((((((sunMask% ["z454/8z260/1z270/2z337/8z321/2z243/4z157/"]) ||| ((sunMask%
    ["z132/8z40/4z261/1z85/4z240/8z224/8z317/1z434/1z108/2z63/4z134/"]) <<< 8192)) |||
    (((sunMask% ["z221/1z86/1z716/8z175/4z85/2z108/4z63/8z74/8z512/"]) ||| (((sunMask%
    ["z109/1z161/1z258/2z171/4z412/2z205/8z288/2z157/8z279/"]) ||| ((sunMask%
    ["z77/4z258/8z44/8z85/4z130/2z1075/1z74/1z138/2z44/2z114/"]) <<< 8192)) <<< 8192)) <<<
    16384)) ||| (((certificateHeads16Mask66 ||| ((sunMask%
    ["z843/4z183/8z302/1z209/1z172/4z283/2z50/"]) <<< 8192)) ||| (((sunMask%
    ["z52/2z216/4z476/4z130/2z299/2z562/8z25/4z36/1z244/"]) ||| (((sunMask%
    ["z308/8z70/4z344/4z81/1z337/4z96/1z74/1z11/8z314/8z404/"]) ||| ((sunMask%
    ["z271/8z149/8z366/2z344/2z569/2z205/1z138/"]) <<< 8192)) <<< 8192)) <<< 16384)) <<< 40960))
    ||| (((((sunMask% ["z54/8z107/1z51/2z56/2z498/4z771/1z142/4z362/"]) ||| ((sunMask%
    ["z42/2z862/1z326/8z29/8z141/2z70/1z191/8z347/1z32/"]) <<< 8192)) |||
    ((certificateHeads16Mask67 ||| ((certificateHeads16Mask68 ||| ((sunMask%
    ["z44/1z26/8z220/4z321/1z367/4z201/100000004z374/4z115/2z318/4z45/"]) <<< 8192)) <<< 8192))
    <<< 16384)) ||| ((((sunMask% ["z97/1z71/8z10/4z216/1z281/8z51/2z427/8z531/2z258/4z97/"]) |||
    ((certificateHeads16Mask69 ||| ((sunMask% ["z642/2z142/8z227/1z116/8z141/2z633/4z141/"]) <<<
    8192)) <<< 8192)) ||| (((sunMask%
    ["z676/1z303/2z123/4z89/4z81/1z227/1z34/4z63/8z107/1z247/4z88/"]) ||| (((sunMask%
    ["z309/1z341/8z239/8z194/8z171/2z73/1z270/2z415/1z28/"]) ||| ((sunMask%
    ["z505/4z81/1z217/4z494/4z441/8z305/"]) <<< 8192)) <<< 8192)) <<< 24576)) <<< 40960)) <<<
    81920)) <<< 163840)) <<< 327680)) ||| ((((((((sunMask%
    ["z70/1z217/4z283/2z367/1z172/4z434/4z355/2z143/"]) ||| ((sunMask%
    ["z198/8z993/2z55/1z138/2z104/2z127/8z265/4z78/8z82/"]) <<< 8192)) ||| (((sunMask%
    ["z105/2z427/8z73/4z412/2z224/2z10/1z626/8z62/1z44/1z56/"]) ||| (((sunMask%
    ["z16/8z550/4z318/8z434/8z107/1z63/2z554/"]) ||| ((sunMask%
    ["z50/4z445/2z70/1z701/8z227/8z221/8z328/"]) <<< 8192)) <<< 8192)) <<< 16384)) |||
    ((((sunMask% ["z414/2z63/4z355/2z351/40001z157/4z250/2z448/"]) ||| ((sunMask%
    ["z35/2z11/2z130/1z172/4z168/8z992/1z217/4z168/8z115/4z31/"]) <<< 8192)) ||| (((sunMask%
    ["z99/1z341/1z142/4z10/2z190/1z164/1z108/2z427/8z520/4z38/"]) ||| (((sunMask%
    ["z607/4z171/1z513/2z262/8z20/1z109/4z40/2z319/"]) ||| ((sunMask%
    ["z457/1z599/1z205/4z56/4z63/8z663/"]) <<< 8192)) <<< 8192)) <<< 16384)) <<< 40960)) |||
    (((((sunMask% ["z304/2z82/8z284/8z835/4z163/2z270/4z104/"]) ||| ((sunMask%
    ["z368/1z66/2z442/1z254/1z235/4z566/4z93/8z17/"]) <<< 8192)) ||| ((certificateHeads16Mask70
    ||| (((sunMask% ["z812/4z29/4z426/1z74/1z187/4z258/8z62/1z193/"]) ||| ((sunMask%
    ["z205/4z261/1z145/4z56/4z14/4z129/1z304/4z108/8z440/1z377/"]) <<< 8192)) <<< 8192)) <<<
    16384)) ||| ((((sunMask% ["z22/8z272/1z371/8z44/8z126/2z108/4z153/8z385/4z516/1z42/"]) |||
    ((sunMask% ["z195/8z141/2z93/4z171/1z1444/"]) <<< 8192)) ||| ((certificateHeads16Mask71 |||
    (((sunMask% ["z98/2z202/8z775/4z141/1z284/1z258/2z262/8z21/"]) ||| (certificateHeads16Mask72
    <<< 8192)) <<< 8192)) <<< 16384)) <<< 40960)) <<< 81920)) ||| ((((((sunMask%
    ["z125/1z131/8z85/4z775/2z63/4z864/"]) ||| ((sunMask%
    ["z257/2z408/4z171/1z761/8z152/1z85/4z208/"]) <<< 8192)) ||| ((certificateHeads16Mask73 |||
    (((sunMask% ["z41/8z107/1z978/2z66/4z225/8z626/"]) ||| ((sunMask%
    ["z82/1z471/2z300/40008z250/4z564/1z168/2z71/2z131/"]) <<< 8192)) <<< 8192)) <<< 16384)) |||
    ((((sunMask% ["z57/8z426/2z179/2z254/2z262/8z171/2z22/8z40/4z21/1z86/8z44/8z475/"]) |||
    (certificateHeads16Mask74 <<< 8192)) ||| (((sunMask%
    ["z143/2z217/1z86/8z1176/200000008z10/4z403/"]) ||| (((sunMask%
    ["z253/2z314/2z202/8z156/2z142/8z354/2z292/1z262/4z65/"]) ||| ((sunMask%
    ["z197/8z141/2z495/4z258/8z85/4z137/4z21/8z184/4z81/1z440/"]) <<< 8192)) <<< 8192)) <<<
    16384)) <<< 40960)) ||| ((((certificateHeads16Mask75 ||| ((sunMask%
    ["z146/4z10/2z29/2z172/8z1687/"]) <<< 8192)) ||| (((sunMask%
    ["z30/2z434/2z29/2z142/8z152/1z63/2z127/8z130/4z764/4z168/"]) ||| (((sunMask%
    ["z27/4z93/8z21/2z85/1z160/4z730/2z217/8z86/8z621/"]) ||| ((sunMask%
    ["z365/4z63/8z325/4z171/1z401/8z55/4z130/2z70/1z52/4z291/1z82/4z32/"]) <<< 8192)) <<< 8192))
    <<< 16384)) ||| ((((sunMask% ["z500/1z191/8z10/4z141/1z26/8z392/1z731/8z50/"]) ||| ((sunMask%
    ["z250/8z227/8z29/1z453/2z103/1z259/4z44/4z666/1000000000"]) <<< 8192)) ||| (((sunMask%
    ["z111/1z153/2z434/2z108/4z21/1z258/2z223/1z349/4z383/"]) ||| (((sunMask%
    ["z33/2z494/2z183/4z141/1z284/1z71/8z14/8z62/1z758/"]) ||| (certificateHeads16Mask76 <<<
    8192)) <<< 8192)) <<< 16384)) <<< 40960)) <<< 81920)) <<< 163840)) ||| (((((((sunMask%
    ["z319/2z434/2z85/8z269/1z168/2z434/2z172/8z160/"]) ||| (certificateHeads16Mask77 <<< 8192))
    ||| (((sunMask% ["z174/4z414/1z345/2z130/1z86/8z107/1z464/1z202/4z81/1z36/"]) |||
    ((certificateHeads16Mask78 ||| ((sunMask%
    ["z246/2z172/8z332/1z11/8z415/4z238/2z364/8z100/4z162/"]) <<< 8192)) <<< 8192)) <<< 16384))
    ||| ((((sunMask% ["z727/8z434/8z885/"]) ||| ((sunMask%
    ["z15/8z441/2z67/8z95/1z86/1z142/4z213/8z85/4z145/2z498/4z227/4z23/"]) <<< 8192)) |||
    (((sunMask% ["z83/8z50/1z86/1z119/1z82/4z14/4z984/1z135/2z127/8z89/8z269/"]) ||| (((sunMask%
    ["z72/4z426/1z348/2z258/4z44/4z264/1z630/"]) ||| (certificateHeads16Mask79 <<< 8192)) <<<
    8192)) <<< 16384)) <<< 40960)) ||| (((((sunMask% ["z80/8z77/1z633/2z656/2z262/8z335/"]) |||
    ((sunMask% ["z433/1z119/1z362/1z210/2z719/2z10/1z131/8z40/4z16/"]) <<< 8192)) ||| (((sunMask%
    ["z243/8z74/8z355/4z171/1z108/2z149/2z580/1z66/2z127/1z166/"]) ||| (((sunMask%
    ["0002z100/8z476/8z70/4z254/4z44/4z216/1z86/8z791/"]) ||| ((sunMask%
    ["z716/2z160/8z273/2z70/1z427/4z141/1z255/"]) <<< 8192)) <<< 8192)) <<< 16384)) |||
    ((((sunMask% ["z45/1z172/4z119/4z141/1z63/2z149/2z719/2z138/4z494/"]) ||| ((sunMask%
    ["z27/2z213/4z745/2z70/1z44/1z228/2z280/1z138/2z295/"]) <<< 8192)) ||| (((sunMask%
    ["z16/1z719/1z359/1z543/2z217/8z81/2z107/"]) ||| (((sunMask%
    ["z12/1z413/8z246/2z172/8z355/4z201/1z108/2z63/4z470/"]) ||| (certificateHeads16Mask80 <<<
    8192)) <<< 8192)) <<< 16384)) <<< 40960)) <<< 81920)) ||| ((((((sunMask%
    ["z453/4z44/4z171/1z217/4z10/2z265/100000004z100/2z408/4z364/"]) ||| ((sunMask%
    ["z108/1z108/2z44/2z190/1z569/1z302/1z494/1z71/1z154/"]) <<< 8192)) ||| (((sunMask%
    ["z150/2z202/8z14/8z81/2z607/8z171/2z130/1z427/4z85/2z172/"]) ||| (((sunMask%
    ["z160/1z53/1z119/1z85/4z120/8z1172/8z97/4z235/"]) ||| (certificateHeads16Mask81 <<< 8192))
    <<< 8192)) <<< 16384)) ||| (((certificateHeads16Mask82 ||| ((sunMask%
    ["z17/2z217/8z44/8z62/1z18/2z693/4z298/2z217/1z258/2z215/"]) <<< 8192)) ||| (((sunMask%
    ["z486/1z14/1z258/2z640/1z491/8z154/"]) ||| (((sunMask%
    ["z425/1z56/1z225/2z33/4z10/2z775/1z127/4z216/1z21/2z150/4"]) ||| ((sunMask%
    ["z51/4z116/4z120/8z355/4z516/1z280/4z412/2z70/1z120/"]) <<< 8192)) <<< 8192)) <<< 16384))
    <<< 40960)) ||| (((((sunMask% ["z19/2z187/8z70/4z426/1z74/1z359/1z74/1z142/4z355/2z333/"])
    ||| (certificateHeads16Mask83 <<< 8192)) ||| (((sunMask%
    ["z113/2z56/2z63/4z434/4z153/8z531/2z692/"]) ||| (((sunMask%
    ["z804/1z224/1z273/2z138/4z605/"]) ||| (certificateHeads16Mask84 <<< 8192)) <<< 8192)) <<<
    16384)) ||| (((certificateHeads16Mask85 ||| (((sunMask%
    ["z52/200000008z100/4z141/1z11/8z216/2z217/8z130/4z846/1z319/"]) ||| ((sunMask%
    ["z79/4z434/4z63/8z1469/"]) <<< 8192)) <<< 8192)) ||| (((sunMask%
    ["z16/8z257/1z419/1z517/4z141/1z509/1z183/"]) ||| ((certificateHeads16Mask86 ||| ((sunMask%
    ["01z34/4z171/1z74/1z362/"]) <<< 8192)) <<< 8192)) <<< 24576)) <<< 40960)) <<< 81920)) <<<
    163840)) <<< 327680)) <<< 663552)))


theorem cm16y1 : cover 16 b16x0 11 2048 = mask16y1 := by decide +kernel
end Sun273568.Batch
