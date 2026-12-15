/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Pool contributors
-/

module

public import LeanPool.Collatz.Certificate.Interval
public import LeanPool.Collatz.Certificate.Sieve.Replay2167
public import LeanPool.Collatz.Certificate.Sieve.Replay2168
public import LeanPool.Collatz.Certificate.Sieve.Replay2169
public import LeanPool.Collatz.Certificate.Sieve.Replay2170
public import LeanPool.Collatz.Certificate.Sieve.Replay2171
public import LeanPool.Collatz.Certificate.Sieve.Replay2172
public import LeanPool.Collatz.Certificate.Sieve.Replay2173
public import LeanPool.Collatz.Certificate.Sieve.Replay2174
public import LeanPool.Collatz.Certificate.Sieve.Replay2175
public import LeanPool.Collatz.Certificate.Sieve.Replay2176
public import LeanPool.Collatz.Certificate.Sieve.Replay2177
public import LeanPool.Collatz.Certificate.Sieve.Replay2178
public import LeanPool.Collatz.Certificate.Sieve.Replay2179
public import LeanPool.Collatz.Certificate.Sieve.Replay2180
public import LeanPool.Collatz.Certificate.Sieve.Replay2181
public import LeanPool.Collatz.Certificate.Sieve.Replay2182
public import LeanPool.Collatz.Certificate.Sieve.Replay2183
public import LeanPool.Collatz.Certificate.Sieve.Replay2184
public import LeanPool.Collatz.Certificate.Sieve.Replay2185
public import LeanPool.Collatz.Certificate.Sieve.Replay2186
public import LeanPool.Collatz.Certificate.Sieve.Replay2187
public import LeanPool.Collatz.Certificate.Sieve.Replay2188
public import LeanPool.Collatz.Certificate.Sieve.Replay2189
public import LeanPool.Collatz.Certificate.Sieve.Replay2190
public import LeanPool.Collatz.Certificate.Sieve.Replay2191
public import LeanPool.Collatz.Certificate.Sieve.Replay2192
public import LeanPool.Collatz.Certificate.Sieve.Replay2193
public import LeanPool.Collatz.Certificate.Sieve.Replay2194
public import LeanPool.Collatz.Certificate.Sieve.Replay2195
public import LeanPool.Collatz.Certificate.Sieve.Replay2196
public import LeanPool.Collatz.Certificate.Sieve.Replay2197
public import LeanPool.Collatz.Certificate.Sieve.Replay2198
public import LeanPool.Collatz.Certificate.Sieve.Replay2199
public import LeanPool.Collatz.Certificate.Sieve.Replay2200
public import LeanPool.Collatz.Certificate.Sieve.Replay2201
public import LeanPool.Collatz.Certificate.Sieve.Replay2202
public import LeanPool.Collatz.Certificate.Sieve.Replay2203
public import LeanPool.Collatz.Certificate.Sieve.Replay2204
public import LeanPool.Collatz.Certificate.Sieve.Replay2205
public import LeanPool.Collatz.Certificate.Sieve.Replay2206
public import LeanPool.Collatz.Certificate.Sieve.Replay2207
public import LeanPool.Collatz.Certificate.Sieve.Replay2208
public import LeanPool.Collatz.Certificate.Sieve.Replay2209
public import LeanPool.Collatz.Certificate.Sieve.Replay2210
public import LeanPool.Collatz.Certificate.Sieve.Replay2211
public import LeanPool.Collatz.Certificate.Sieve.Replay2212
public import LeanPool.Collatz.Certificate.Sieve.Replay2213
public import LeanPool.Collatz.Certificate.Sieve.Replay2214
public import LeanPool.Collatz.Certificate.Sieve.Replay2215

/-! # Combine the checked residue classes in a block -/

public section

namespace Collatz.Certificate

private theorem class_16_17279 :
    boundedSieve 434 1000 8 16 17279 = true :=
  boundedSieve_of_children class_17_17279 class_17_82815

private theorem class_15_17279 :
    boundedSieve 434 1000 9 15 17279 = true :=
  boundedSieve_of_children class_16_17279 class_16_50047

private theorem class_14_895 :
    boundedSieve 434 1000 10 14 895 = true :=
  boundedSieve_of_children class_15_895 class_15_17279

private theorem class_13_895 :
    boundedSieve 434 1000 11 13 895 = true :=
  boundedSieve_of_children class_14_895 class_14_9087

private theorem class_16_54143 :
    boundedSieve 434 1000 8 16 54143 = true :=
  boundedSieve_of_children class_17_54143 class_17_119679

private theorem class_15_21375 :
    boundedSieve 434 1000 9 15 21375 = true :=
  boundedSieve_of_children class_16_21375 class_16_54143

private theorem class_14_4991 :
    boundedSieve 434 1000 10 14 4991 = true :=
  boundedSieve_of_children class_15_4991 class_15_21375

private theorem class_16_13183 :
    boundedSieve 434 1000 8 16 13183 = true :=
  boundedSieve_of_children class_17_13183 class_17_78719

private theorem class_15_13183 :
    boundedSieve 434 1000 9 15 13183 = true :=
  boundedSieve_of_children class_16_13183 class_16_45951

private theorem class_16_29567 :
    boundedSieve 434 1000 8 16 29567 = true :=
  boundedSieve_of_children class_17_29567 class_17_95103

private theorem class_16_62335 :
    boundedSieve 434 1000 8 16 62335 = true :=
  boundedSieve_of_children class_17_62335 class_17_127871

private theorem class_15_29567 :
    boundedSieve 434 1000 9 15 29567 = true :=
  boundedSieve_of_children class_16_29567 class_16_62335

private theorem class_14_13183 :
    boundedSieve 434 1000 10 14 13183 = true :=
  boundedSieve_of_children class_15_13183 class_15_29567

private theorem class_13_4991 :
    boundedSieve 434 1000 11 13 4991 = true :=
  boundedSieve_of_children class_14_4991 class_14_13183

private theorem class_12_895 :
    boundedSieve 434 1000 12 12 895 = true :=
  boundedSieve_of_children class_13_895 class_13_4991

private theorem class_16_2943 :
    boundedSieve 434 1000 8 16 2943 = true :=
  boundedSieve_of_children class_17_2943 class_17_68479

private theorem class_16_35711 :
    boundedSieve 434 1000 8 16 35711 = true :=
  boundedSieve_of_children class_17_35711 class_17_101247

private theorem class_15_2943 :
    boundedSieve 434 1000 9 15 2943 = true :=
  boundedSieve_of_children class_16_2943 class_16_35711

private theorem class_16_19327 :
    boundedSieve 434 1000 8 16 19327 = true :=
  boundedSieve_of_children class_17_19327 class_17_84863

private theorem class_16_52095 :
    boundedSieve 434 1000 8 16 52095 = true :=
  boundedSieve_of_children class_17_52095 class_17_117631

private theorem class_15_19327 :
    boundedSieve 434 1000 9 15 19327 = true :=
  boundedSieve_of_children class_16_19327 class_16_52095

private theorem class_14_2943 :
    boundedSieve 434 1000 10 14 2943 = true :=
  boundedSieve_of_children class_15_2943 class_15_19327

private theorem class_16_11135 :
    boundedSieve 434 1000 8 16 11135 = true :=
  boundedSieve_of_children class_17_11135 class_17_76671

private theorem class_15_11135 :
    boundedSieve 434 1000 9 15 11135 = true :=
  boundedSieve_of_children class_16_11135 class_16_43903

private theorem class_16_27519 :
    boundedSieve 434 1000 8 16 27519 = true :=
  boundedSieve_of_children class_17_27519 class_17_93055

private theorem class_16_60287 :
    boundedSieve 434 1000 8 16 60287 = true :=
  boundedSieve_of_children class_17_60287 class_17_125823

private theorem class_15_27519 :
    boundedSieve 434 1000 9 15 27519 = true :=
  boundedSieve_of_children class_16_27519 class_16_60287

private theorem class_14_11135 :
    boundedSieve 434 1000 10 14 11135 = true :=
  boundedSieve_of_children class_15_11135 class_15_27519

private theorem class_13_2943 :
    boundedSieve 434 1000 11 13 2943 = true :=
  boundedSieve_of_children class_14_2943 class_14_11135

private theorem class_16_39807 :
    boundedSieve 434 1000 8 16 39807 = true :=
  boundedSieve_of_children class_17_39807 class_17_105343

private theorem class_15_7039 :
    boundedSieve 434 1000 9 15 7039 = true :=
  boundedSieve_of_children class_16_7039 class_16_39807

private theorem class_14_7039 :
    boundedSieve 434 1000 10 14 7039 = true :=
  boundedSieve_of_children class_15_7039 class_15_23423

private theorem class_16_15231 :
    boundedSieve 434 1000 8 16 15231 = true :=
  boundedSieve_of_children class_17_15231 class_17_80767

private theorem class_16_47999 :
    boundedSieve 434 1000 8 16 47999 = true :=
  boundedSieve_of_children class_17_47999 class_17_113535

private theorem class_15_15231 :
    boundedSieve 434 1000 9 15 15231 = true :=
  boundedSieve_of_children class_16_15231 class_16_47999

private theorem class_16_64383 :
    boundedSieve 434 1000 8 16 64383 = true :=
  boundedSieve_of_children class_17_64383 class_17_129919

private theorem class_15_31615 :
    boundedSieve 434 1000 9 15 31615 = true :=
  boundedSieve_of_children class_16_31615 class_16_64383

private theorem class_14_15231 :
    boundedSieve 434 1000 10 14 15231 = true :=
  boundedSieve_of_children class_15_15231 class_15_31615

private theorem class_13_7039 :
    boundedSieve 434 1000 11 13 7039 = true :=
  boundedSieve_of_children class_14_7039 class_14_15231

private theorem class_12_2943 :
    boundedSieve 434 1000 12 12 2943 = true :=
  boundedSieve_of_children class_13_2943 class_13_7039

private theorem class_11_895 :
    boundedSieve 434 1000 13 11 895 = true :=
  boundedSieve_of_children class_12_895 class_12_2943

private theorem class_16_1919 :
    boundedSieve 434 1000 8 16 1919 = true :=
  boundedSieve_of_children class_17_1919 class_17_67455

private theorem class_15_1919 :
    boundedSieve 434 1000 9 15 1919 = true :=
  boundedSieve_of_children class_16_1919 class_16_34687

private theorem class_16_18303 :
    boundedSieve 434 1000 8 16 18303 = true :=
  boundedSieve_of_children class_17_18303 class_17_83839

private theorem class_16_51071 :
    boundedSieve 434 1000 8 16 51071 = true :=
  boundedSieve_of_children class_17_51071 class_17_116607

private theorem class_15_18303 :
    boundedSieve 434 1000 9 15 18303 = true :=
  boundedSieve_of_children class_16_18303 class_16_51071

private theorem class_14_1919 :
    boundedSieve 434 1000 10 14 1919 = true :=
  boundedSieve_of_children class_15_1919 class_15_18303

private theorem class_16_42879 :
    boundedSieve 434 1000 8 16 42879 = true :=
  boundedSieve_of_children class_17_42879 class_17_108415

private theorem class_15_10111 :
    boundedSieve 434 1000 9 15 10111 = true :=
  boundedSieve_of_children class_16_10111 class_16_42879

private theorem class_14_10111 :
    boundedSieve 434 1000 10 14 10111 = true :=
  boundedSieve_of_children class_15_10111 class_15_26495

private theorem class_13_1919 :
    boundedSieve 434 1000 11 13 1919 = true :=
  boundedSieve_of_children class_14_1919 class_14_10111

private theorem class_16_6015 :
    boundedSieve 434 1000 8 16 6015 = true :=
  boundedSieve_of_children class_17_6015 class_17_71551

private theorem class_15_6015 :
    boundedSieve 434 1000 9 15 6015 = true :=
  boundedSieve_of_children class_16_6015 class_16_38783

private theorem class_14_6015 :
    boundedSieve 434 1000 10 14 6015 = true :=
  boundedSieve_of_children class_15_6015 class_15_22399

private theorem class_13_6015 :
    boundedSieve 434 1000 11 13 6015 = true :=
  boundedSieve_of_children class_14_6015 class_14_14207

private theorem class_12_1919 :
    boundedSieve 434 1000 12 12 1919 = true :=
  boundedSieve_of_children class_13_1919 class_13_6015

private theorem class_16_49023 :
    boundedSieve 434 1000 8 16 49023 = true :=
  boundedSieve_of_children class_17_49023 class_17_114559

private theorem class_15_16255 :
    boundedSieve 434 1000 9 15 16255 = true :=
  boundedSieve_of_children class_16_16255 class_16_49023

private theorem class_14_16255 :
    boundedSieve 434 1000 10 14 16255 = true :=
  boundedSieve_of_children class_15_16255 class_15_32639

private theorem class_13_8063 :
    boundedSieve 434 1000 11 13 8063 = true :=
  boundedSieve_of_children class_14_8063 class_14_16255

private theorem class_12_3967 :
    boundedSieve 434 1000 12 12 3967 = true :=
  boundedSieve_of_children class_13_3967 class_13_8063

private theorem class_11_1919 :
    boundedSieve 434 1000 13 11 1919 = true :=
  boundedSieve_of_children class_12_1919 class_12_3967

private theorem class_10_895 :
    boundedSieve 434 1000 14 10 895 = true :=
  boundedSieve_of_children class_11_895 class_11_1919

private theorem singleton_880 : kallFrom (boundedSieve 434 1000 14 10) 880 1 = true :=
  kallFrom_single class_10_880

private theorem singleton_881 : kallFrom (boundedSieve 434 1000 14 10) 881 1 = true :=
  kallFrom_single class_10_881

private theorem range_880_882 : kallFrom (boundedSieve 434 1000 14 10) 880 2 = true :=
  kallFrom_append (l1 := 1) (l2 := 1) singleton_880 singleton_881

private theorem singleton_882 : kallFrom (boundedSieve 434 1000 14 10) 882 1 = true :=
  kallFrom_single class_10_882

private theorem singleton_883 : kallFrom (boundedSieve 434 1000 14 10) 883 1 = true :=
  kallFrom_single class_10_883

private theorem range_882_884 : kallFrom (boundedSieve 434 1000 14 10) 882 2 = true :=
  kallFrom_append (l1 := 1) (l2 := 1) singleton_882 singleton_883

private theorem range_880_884 : kallFrom (boundedSieve 434 1000 14 10) 880 4 = true :=
  kallFrom_append (l1 := 2) (l2 := 2) range_880_882 range_882_884

private theorem singleton_884 : kallFrom (boundedSieve 434 1000 14 10) 884 1 = true :=
  kallFrom_single class_10_884

private theorem singleton_885 : kallFrom (boundedSieve 434 1000 14 10) 885 1 = true :=
  kallFrom_single class_10_885

private theorem range_884_886 : kallFrom (boundedSieve 434 1000 14 10) 884 2 = true :=
  kallFrom_append (l1 := 1) (l2 := 1) singleton_884 singleton_885

private theorem singleton_886 : kallFrom (boundedSieve 434 1000 14 10) 886 1 = true :=
  kallFrom_single class_10_886

private theorem singleton_887 : kallFrom (boundedSieve 434 1000 14 10) 887 1 = true :=
  kallFrom_single class_10_887

private theorem range_886_888 : kallFrom (boundedSieve 434 1000 14 10) 886 2 = true :=
  kallFrom_append (l1 := 1) (l2 := 1) singleton_886 singleton_887

private theorem range_884_888 : kallFrom (boundedSieve 434 1000 14 10) 884 4 = true :=
  kallFrom_append (l1 := 2) (l2 := 2) range_884_886 range_886_888

private theorem range_880_888 : kallFrom (boundedSieve 434 1000 14 10) 880 8 = true :=
  kallFrom_append (l1 := 4) (l2 := 4) range_880_884 range_884_888

private theorem singleton_888 : kallFrom (boundedSieve 434 1000 14 10) 888 1 = true :=
  kallFrom_single class_10_888

private theorem singleton_889 : kallFrom (boundedSieve 434 1000 14 10) 889 1 = true :=
  kallFrom_single class_10_889

private theorem range_888_890 : kallFrom (boundedSieve 434 1000 14 10) 888 2 = true :=
  kallFrom_append (l1 := 1) (l2 := 1) singleton_888 singleton_889

private theorem singleton_890 : kallFrom (boundedSieve 434 1000 14 10) 890 1 = true :=
  kallFrom_single class_10_890

private theorem singleton_891 : kallFrom (boundedSieve 434 1000 14 10) 891 1 = true :=
  kallFrom_single class_10_891

private theorem range_890_892 : kallFrom (boundedSieve 434 1000 14 10) 890 2 = true :=
  kallFrom_append (l1 := 1) (l2 := 1) singleton_890 singleton_891

private theorem range_888_892 : kallFrom (boundedSieve 434 1000 14 10) 888 4 = true :=
  kallFrom_append (l1 := 2) (l2 := 2) range_888_890 range_890_892

private theorem singleton_892 : kallFrom (boundedSieve 434 1000 14 10) 892 1 = true :=
  kallFrom_single class_10_892

private theorem singleton_893 : kallFrom (boundedSieve 434 1000 14 10) 893 1 = true :=
  kallFrom_single class_10_893

private theorem range_892_894 : kallFrom (boundedSieve 434 1000 14 10) 892 2 = true :=
  kallFrom_append (l1 := 1) (l2 := 1) singleton_892 singleton_893

private theorem singleton_894 : kallFrom (boundedSieve 434 1000 14 10) 894 1 = true :=
  kallFrom_single class_10_894

private theorem singleton_895 : kallFrom (boundedSieve 434 1000 14 10) 895 1 = true :=
  kallFrom_single class_10_895

private theorem range_894_896 : kallFrom (boundedSieve 434 1000 14 10) 894 2 = true :=
  kallFrom_append (l1 := 1) (l2 := 1) singleton_894 singleton_895

private theorem range_892_896 : kallFrom (boundedSieve 434 1000 14 10) 892 4 = true :=
  kallFrom_append (l1 := 2) (l2 := 2) range_892_894 range_894_896

private theorem range_888_896 : kallFrom (boundedSieve 434 1000 14 10) 888 8 = true :=
  kallFrom_append (l1 := 4) (l2 := 4) range_888_892 range_892_896

private theorem range_880_896 : kallFrom (boundedSieve 434 1000 14 10) 880 16 = true :=
  kallFrom_append (l1 := 8) (l2 := 8) range_880_888 range_888_896

theorem block_880_896 : kallFrom (boundedSieve 434 1000 14 10) 880 16 = true := range_880_896

end Collatz.Certificate
