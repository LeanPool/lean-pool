/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Pool contributors
-/

module

public import LeanPool.Collatz.Certificate.Interval
public import LeanPool.Collatz.Certificate.Sieve.Replay2012
public import LeanPool.Collatz.Certificate.Sieve.Replay2013
public import LeanPool.Collatz.Certificate.Sieve.Replay2014
public import LeanPool.Collatz.Certificate.Sieve.Replay2015
public import LeanPool.Collatz.Certificate.Sieve.Replay2016
public import LeanPool.Collatz.Certificate.Sieve.Replay2017
public import LeanPool.Collatz.Certificate.Sieve.Replay2018
public import LeanPool.Collatz.Certificate.Sieve.Replay2019
public import LeanPool.Collatz.Certificate.Sieve.Replay2020
public import LeanPool.Collatz.Certificate.Sieve.Replay2021
public import LeanPool.Collatz.Certificate.Sieve.Replay2022
public import LeanPool.Collatz.Certificate.Sieve.Replay2023
public import LeanPool.Collatz.Certificate.Sieve.Replay2024
public import LeanPool.Collatz.Certificate.Sieve.Replay2025
public import LeanPool.Collatz.Certificate.Sieve.Replay2026
public import LeanPool.Collatz.Certificate.Sieve.Replay2027
public import LeanPool.Collatz.Certificate.Sieve.Replay2028
public import LeanPool.Collatz.Certificate.Sieve.Replay2029
public import LeanPool.Collatz.Certificate.Sieve.Replay2030
public import LeanPool.Collatz.Certificate.Sieve.Replay2031
public import LeanPool.Collatz.Certificate.Sieve.Replay2032
public import LeanPool.Collatz.Certificate.Sieve.Replay2033

/-! # Combine the checked residue classes in a block -/

public section

namespace Collatz.Certificate

private theorem class_16_41791 :
    boundedSieve 434 1000 8 16 41791 = true :=
  boundedSieve_of_children class_17_41791 class_17_107327

private theorem class_15_9023 :
    boundedSieve 434 1000 9 15 9023 = true :=
  boundedSieve_of_children class_16_9023 class_16_41791

private theorem class_14_9023 :
    boundedSieve 434 1000 10 14 9023 = true :=
  boundedSieve_of_children class_15_9023 class_15_25407

private theorem class_13_831 :
    boundedSieve 434 1000 11 13 831 = true :=
  boundedSieve_of_children class_14_831 class_14_9023

private theorem class_12_831 :
    boundedSieve 434 1000 12 12 831 = true :=
  boundedSieve_of_children class_13_831 class_13_4927

private theorem class_16_35647 :
    boundedSieve 434 1000 8 16 35647 = true :=
  boundedSieve_of_children class_17_35647 class_17_101183

private theorem class_15_2879 :
    boundedSieve 434 1000 9 15 2879 = true :=
  boundedSieve_of_children class_16_2879 class_16_35647

private theorem class_14_2879 :
    boundedSieve 434 1000 10 14 2879 = true :=
  boundedSieve_of_children class_15_2879 class_15_19263

private theorem class_16_11071 :
    boundedSieve 434 1000 8 16 11071 = true :=
  boundedSieve_of_children class_17_11071 class_17_76607

private theorem class_16_43839 :
    boundedSieve 434 1000 8 16 43839 = true :=
  boundedSieve_of_children class_17_43839 class_17_109375

private theorem class_15_11071 :
    boundedSieve 434 1000 9 15 11071 = true :=
  boundedSieve_of_children class_16_11071 class_16_43839

private theorem class_16_60223 :
    boundedSieve 434 1000 8 16 60223 = true :=
  boundedSieve_of_children class_17_60223 class_17_125759

private theorem class_15_27455 :
    boundedSieve 434 1000 9 15 27455 = true :=
  boundedSieve_of_children class_16_27455 class_16_60223

private theorem class_14_11071 :
    boundedSieve 434 1000 10 14 11071 = true :=
  boundedSieve_of_children class_15_11071 class_15_27455

private theorem class_13_2879 :
    boundedSieve 434 1000 11 13 2879 = true :=
  boundedSieve_of_children class_14_2879 class_14_11071

private theorem class_16_64319 :
    boundedSieve 434 1000 8 16 64319 = true :=
  boundedSieve_of_children class_17_64319 class_17_129855

private theorem class_15_31551 :
    boundedSieve 434 1000 9 15 31551 = true :=
  boundedSieve_of_children class_16_31551 class_16_64319

private theorem class_14_15167 :
    boundedSieve 434 1000 10 14 15167 = true :=
  boundedSieve_of_children class_15_15167 class_15_31551

private theorem class_13_6975 :
    boundedSieve 434 1000 11 13 6975 = true :=
  boundedSieve_of_children class_14_6975 class_14_15167

private theorem class_12_2879 :
    boundedSieve 434 1000 12 12 2879 = true :=
  boundedSieve_of_children class_13_2879 class_13_6975

private theorem class_11_831 :
    boundedSieve 434 1000 13 11 831 = true :=
  boundedSieve_of_children class_12_831 class_12_2879

private theorem class_16_7999 :
    boundedSieve 434 1000 8 16 7999 = true :=
  boundedSieve_of_children class_17_7999 class_17_73535

private theorem class_15_7999 :
    boundedSieve 434 1000 9 15 7999 = true :=
  boundedSieve_of_children class_16_7999 class_16_40767

private theorem class_14_7999 :
    boundedSieve 434 1000 10 14 7999 = true :=
  boundedSieve_of_children class_15_7999 class_15_24383

private theorem class_13_7999 :
    boundedSieve 434 1000 11 13 7999 = true :=
  boundedSieve_of_children class_14_7999 class_14_16191

private theorem class_12_3903 :
    boundedSieve 434 1000 12 12 3903 = true :=
  boundedSieve_of_children class_13_3903 class_13_7999

private theorem class_11_1855 :
    boundedSieve 434 1000 13 11 1855 = true :=
  boundedSieve_of_children class_12_1855 class_12_3903

private theorem class_10_831 :
    boundedSieve 434 1000 14 10 831 = true :=
  boundedSieve_of_children class_11_831 class_11_1855

private theorem singleton_816 : kallFrom (boundedSieve 434 1000 14 10) 816 1 = true :=
  kallFrom_single class_10_816

private theorem singleton_817 : kallFrom (boundedSieve 434 1000 14 10) 817 1 = true :=
  kallFrom_single class_10_817

private theorem range_816_818 : kallFrom (boundedSieve 434 1000 14 10) 816 2 = true :=
  kallFrom_append (l1 := 1) (l2 := 1) singleton_816 singleton_817

private theorem singleton_818 : kallFrom (boundedSieve 434 1000 14 10) 818 1 = true :=
  kallFrom_single class_10_818

private theorem singleton_819 : kallFrom (boundedSieve 434 1000 14 10) 819 1 = true :=
  kallFrom_single class_10_819

private theorem range_818_820 : kallFrom (boundedSieve 434 1000 14 10) 818 2 = true :=
  kallFrom_append (l1 := 1) (l2 := 1) singleton_818 singleton_819

private theorem range_816_820 : kallFrom (boundedSieve 434 1000 14 10) 816 4 = true :=
  kallFrom_append (l1 := 2) (l2 := 2) range_816_818 range_818_820

private theorem singleton_820 : kallFrom (boundedSieve 434 1000 14 10) 820 1 = true :=
  kallFrom_single class_10_820

private theorem singleton_821 : kallFrom (boundedSieve 434 1000 14 10) 821 1 = true :=
  kallFrom_single class_10_821

private theorem range_820_822 : kallFrom (boundedSieve 434 1000 14 10) 820 2 = true :=
  kallFrom_append (l1 := 1) (l2 := 1) singleton_820 singleton_821

private theorem singleton_822 : kallFrom (boundedSieve 434 1000 14 10) 822 1 = true :=
  kallFrom_single class_10_822

private theorem singleton_823 : kallFrom (boundedSieve 434 1000 14 10) 823 1 = true :=
  kallFrom_single class_10_823

private theorem range_822_824 : kallFrom (boundedSieve 434 1000 14 10) 822 2 = true :=
  kallFrom_append (l1 := 1) (l2 := 1) singleton_822 singleton_823

private theorem range_820_824 : kallFrom (boundedSieve 434 1000 14 10) 820 4 = true :=
  kallFrom_append (l1 := 2) (l2 := 2) range_820_822 range_822_824

private theorem range_816_824 : kallFrom (boundedSieve 434 1000 14 10) 816 8 = true :=
  kallFrom_append (l1 := 4) (l2 := 4) range_816_820 range_820_824

private theorem singleton_824 : kallFrom (boundedSieve 434 1000 14 10) 824 1 = true :=
  kallFrom_single class_10_824

private theorem singleton_825 : kallFrom (boundedSieve 434 1000 14 10) 825 1 = true :=
  kallFrom_single class_10_825

private theorem range_824_826 : kallFrom (boundedSieve 434 1000 14 10) 824 2 = true :=
  kallFrom_append (l1 := 1) (l2 := 1) singleton_824 singleton_825

private theorem singleton_826 : kallFrom (boundedSieve 434 1000 14 10) 826 1 = true :=
  kallFrom_single class_10_826

private theorem singleton_827 : kallFrom (boundedSieve 434 1000 14 10) 827 1 = true :=
  kallFrom_single class_10_827

private theorem range_826_828 : kallFrom (boundedSieve 434 1000 14 10) 826 2 = true :=
  kallFrom_append (l1 := 1) (l2 := 1) singleton_826 singleton_827

private theorem range_824_828 : kallFrom (boundedSieve 434 1000 14 10) 824 4 = true :=
  kallFrom_append (l1 := 2) (l2 := 2) range_824_826 range_826_828

private theorem singleton_828 : kallFrom (boundedSieve 434 1000 14 10) 828 1 = true :=
  kallFrom_single class_10_828

private theorem singleton_829 : kallFrom (boundedSieve 434 1000 14 10) 829 1 = true :=
  kallFrom_single class_10_829

private theorem range_828_830 : kallFrom (boundedSieve 434 1000 14 10) 828 2 = true :=
  kallFrom_append (l1 := 1) (l2 := 1) singleton_828 singleton_829

private theorem singleton_830 : kallFrom (boundedSieve 434 1000 14 10) 830 1 = true :=
  kallFrom_single class_10_830

private theorem singleton_831 : kallFrom (boundedSieve 434 1000 14 10) 831 1 = true :=
  kallFrom_single class_10_831

private theorem range_830_832 : kallFrom (boundedSieve 434 1000 14 10) 830 2 = true :=
  kallFrom_append (l1 := 1) (l2 := 1) singleton_830 singleton_831

private theorem range_828_832 : kallFrom (boundedSieve 434 1000 14 10) 828 4 = true :=
  kallFrom_append (l1 := 2) (l2 := 2) range_828_830 range_830_832

private theorem range_824_832 : kallFrom (boundedSieve 434 1000 14 10) 824 8 = true :=
  kallFrom_append (l1 := 4) (l2 := 4) range_824_828 range_828_832

private theorem range_816_832 : kallFrom (boundedSieve 434 1000 14 10) 816 16 = true :=
  kallFrom_append (l1 := 8) (l2 := 8) range_816_824 range_824_832

theorem block_816_832 : kallFrom (boundedSieve 434 1000 14 10) 816 16 = true := range_816_832

end Collatz.Certificate
