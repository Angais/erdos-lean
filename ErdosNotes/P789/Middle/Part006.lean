import ErdosNotes.P789.Middle.Core

set_option maxRecDepth 8192
set_option maxHeartbeats 0
namespace Erdos789.Middle

theorem v1916 : checked 10 1916 = true := by decide +kernel
theorem v3834 : checked 11 3834 = true := by decide +kernel
theorem v7670 : checked 12 7670 = true := by decide +kernel
theorem v15342 : checked 13 15342 = true := by decide +kernel
theorem v30686 : checked 14 30686 = true := by decide +kernel
theorem v61374 : checked 15 61374 = true := by decide +kernel
theorem v122750 : checked 16 122750 = true := by decide +kernel
theorem v245502 : checked 17 245502 = true := by decide +kernel
theorem v491006 : checked 18 491006 = true := by decide +kernel
theorem v982014 : checked 19 982014 = true := by decide +kernel
theorem v1964030 : checked 20 1964030 = true := by decide +kernel
theorem v3928062 : checked 21 3928062 = true := by decide +kernel
theorem v7856126 : checked 22 7856126 = true := by decide +kernel
theorem v15712254 : checked 23 15712254 = true := by decide +kernel
theorem v15712255 : checked 23 15712255 = true := by decide +kernel
theorem v7856127 : checked 22 7856127 = true := join 22 7856127 (by decide +kernel) v15712254 v15712255
theorem v3928063 : checked 21 3928063 = true := join 21 3928063 (by decide +kernel) v7856126 v7856127
theorem v1964031 : checked 20 1964031 = true := join 20 1964031 (by decide +kernel) v3928062 v3928063
theorem v982015 : checked 19 982015 = true := join 19 982015 (by decide +kernel) v1964030 v1964031
theorem v491007 : checked 18 491007 = true := join 18 491007 (by decide +kernel) v982014 v982015
theorem v245503 : checked 17 245503 = true := join 17 245503 (by decide +kernel) v491006 v491007
theorem v122751 : checked 16 122751 = true := join 16 122751 (by decide +kernel) v245502 v245503
theorem v61375 : checked 15 61375 = true := join 15 61375 (by decide +kernel) v122750 v122751
theorem v30687 : checked 14 30687 = true := join 14 30687 (by decide +kernel) v61374 v61375
theorem v15343 : checked 13 15343 = true := join 13 15343 (by decide +kernel) v30686 v30687
theorem v7671 : checked 12 7671 = true := join 12 7671 (by decide +kernel) v15342 v15343
theorem v3835 : checked 11 3835 = true := join 11 3835 (by decide +kernel) v7670 v7671
theorem v1917 : checked 10 1917 = true := join 10 1917 (by decide +kernel) v3834 v3835
theorem v958 : checked 9 958 = true := join 9 958 (by decide +kernel) v1916 v1917
theorem v3836 : checked 11 3836 = true := by decide +kernel
theorem v7674 : checked 12 7674 = true := by decide +kernel
theorem v15350 : checked 13 15350 = true := by decide +kernel
theorem v30702 : checked 14 30702 = true := by decide +kernel
theorem v61406 : checked 15 61406 = true := by decide +kernel
theorem v122814 : checked 16 122814 = true := by decide +kernel
theorem v245630 : checked 17 245630 = true := by decide +kernel
theorem v491262 : checked 18 491262 = true := by decide +kernel
theorem v982526 : checked 19 982526 = true := by decide +kernel
theorem v1965054 : checked 20 1965054 = true := by decide +kernel
theorem v3930110 : checked 21 3930110 = true := by decide +kernel
theorem v7860222 : checked 22 7860222 = true := by decide +kernel
theorem v15720446 : checked 23 15720446 = true := by decide +kernel
theorem v15720447 : checked 23 15720447 = true := by decide +kernel
theorem v7860223 : checked 22 7860223 = true := join 22 7860223 (by decide +kernel) v15720446 v15720447
theorem v3930111 : checked 21 3930111 = true := join 21 3930111 (by decide +kernel) v7860222 v7860223
theorem v1965055 : checked 20 1965055 = true := join 20 1965055 (by decide +kernel) v3930110 v3930111
theorem v982527 : checked 19 982527 = true := join 19 982527 (by decide +kernel) v1965054 v1965055
theorem v491263 : checked 18 491263 = true := join 18 491263 (by decide +kernel) v982526 v982527
theorem v245631 : checked 17 245631 = true := join 17 245631 (by decide +kernel) v491262 v491263
theorem v122815 : checked 16 122815 = true := join 16 122815 (by decide +kernel) v245630 v245631
theorem v61407 : checked 15 61407 = true := join 15 61407 (by decide +kernel) v122814 v122815
theorem v30703 : checked 14 30703 = true := join 14 30703 (by decide +kernel) v61406 v61407
theorem v15351 : checked 13 15351 = true := join 13 15351 (by decide +kernel) v30702 v30703
theorem v7675 : checked 12 7675 = true := join 12 7675 (by decide +kernel) v15350 v15351
theorem v3837 : checked 11 3837 = true := join 11 3837 (by decide +kernel) v7674 v7675
theorem v1918 : checked 10 1918 = true := join 10 1918 (by decide +kernel) v3836 v3837
theorem v7676 : checked 12 7676 = true := by decide +kernel
theorem v15354 : checked 13 15354 = true := by decide +kernel
theorem v30710 : checked 14 30710 = true := by decide +kernel
theorem v61422 : checked 15 61422 = true := by decide +kernel
theorem v122846 : checked 16 122846 = true := by decide +kernel
theorem v245694 : checked 17 245694 = true := by decide +kernel
theorem v491390 : checked 18 491390 = true := by decide +kernel
theorem v982782 : checked 19 982782 = true := by decide +kernel
theorem v1965566 : checked 20 1965566 = true := by decide +kernel
theorem v3931134 : checked 21 3931134 = true := by decide +kernel
theorem v7862270 : checked 22 7862270 = true := by decide +kernel
theorem v15724542 : checked 23 15724542 = true := by decide +kernel
theorem v15724543 : checked 23 15724543 = true := by decide +kernel
theorem v7862271 : checked 22 7862271 = true := join 22 7862271 (by decide +kernel) v15724542 v15724543
theorem v3931135 : checked 21 3931135 = true := join 21 3931135 (by decide +kernel) v7862270 v7862271
theorem v1965567 : checked 20 1965567 = true := join 20 1965567 (by decide +kernel) v3931134 v3931135
theorem v982783 : checked 19 982783 = true := join 19 982783 (by decide +kernel) v1965566 v1965567
theorem v491391 : checked 18 491391 = true := join 18 491391 (by decide +kernel) v982782 v982783
theorem v245695 : checked 17 245695 = true := join 17 245695 (by decide +kernel) v491390 v491391
theorem v122847 : checked 16 122847 = true := join 16 122847 (by decide +kernel) v245694 v245695
theorem v61423 : checked 15 61423 = true := join 15 61423 (by decide +kernel) v122846 v122847
theorem v30711 : checked 14 30711 = true := join 14 30711 (by decide +kernel) v61422 v61423
theorem v15355 : checked 13 15355 = true := join 13 15355 (by decide +kernel) v30710 v30711
theorem v7677 : checked 12 7677 = true := join 12 7677 (by decide +kernel) v15354 v15355
theorem v3838 : checked 11 3838 = true := join 11 3838 (by decide +kernel) v7676 v7677
theorem v15356 : checked 13 15356 = true := by decide +kernel
theorem v30714 : checked 14 30714 = true := by decide +kernel
theorem v61430 : checked 15 61430 = true := by decide +kernel
theorem v122862 : checked 16 122862 = true := by decide +kernel
theorem v245726 : checked 17 245726 = true := by decide +kernel
theorem v491454 : checked 18 491454 = true := by decide +kernel
theorem v982910 : checked 19 982910 = true := by decide +kernel
theorem v1965822 : checked 20 1965822 = true := by decide +kernel
theorem v3931646 : checked 21 3931646 = true := by decide +kernel
theorem v7863294 : checked 22 7863294 = true := by decide +kernel
theorem v15726590 : checked 23 15726590 = true := by decide +kernel
theorem v15726591 : checked 23 15726591 = true := by decide +kernel
theorem v7863295 : checked 22 7863295 = true := join 22 7863295 (by decide +kernel) v15726590 v15726591
theorem v3931647 : checked 21 3931647 = true := join 21 3931647 (by decide +kernel) v7863294 v7863295
theorem v1965823 : checked 20 1965823 = true := join 20 1965823 (by decide +kernel) v3931646 v3931647
theorem v982911 : checked 19 982911 = true := join 19 982911 (by decide +kernel) v1965822 v1965823
theorem v491455 : checked 18 491455 = true := join 18 491455 (by decide +kernel) v982910 v982911
theorem v245727 : checked 17 245727 = true := join 17 245727 (by decide +kernel) v491454 v491455
theorem v122863 : checked 16 122863 = true := join 16 122863 (by decide +kernel) v245726 v245727
theorem v61431 : checked 15 61431 = true := join 15 61431 (by decide +kernel) v122862 v122863
theorem v30715 : checked 14 30715 = true := join 14 30715 (by decide +kernel) v61430 v61431
theorem v15357 : checked 13 15357 = true := join 13 15357 (by decide +kernel) v30714 v30715
theorem v7678 : checked 12 7678 = true := join 12 7678 (by decide +kernel) v15356 v15357
theorem v30716 : checked 14 30716 = true := by decide +kernel
theorem v61434 : checked 15 61434 = true := by decide +kernel
theorem v122870 : checked 16 122870 = true := by decide +kernel
theorem v245742 : checked 17 245742 = true := by decide +kernel
theorem v491486 : checked 18 491486 = true := by decide +kernel
theorem v982974 : checked 19 982974 = true := by decide +kernel
theorem v1965950 : checked 20 1965950 = true := by decide +kernel
theorem v3931902 : checked 21 3931902 = true := by decide +kernel
theorem v7863806 : checked 22 7863806 = true := by decide +kernel
theorem v15727614 : checked 23 15727614 = true := by decide +kernel
theorem v31455230 : checked 24 31455230 = true := by decide +kernel
theorem v31455231 : checked 24 31455231 = true := by decide +kernel
theorem v15727615 : checked 23 15727615 = true := join 23 15727615 (by decide +kernel) v31455230 v31455231
theorem v7863807 : checked 22 7863807 = true := join 22 7863807 (by decide +kernel) v15727614 v15727615
theorem v3931903 : checked 21 3931903 = true := join 21 3931903 (by decide +kernel) v7863806 v7863807
theorem v1965951 : checked 20 1965951 = true := join 20 1965951 (by decide +kernel) v3931902 v3931903
theorem v982975 : checked 19 982975 = true := join 19 982975 (by decide +kernel) v1965950 v1965951
theorem v491487 : checked 18 491487 = true := join 18 491487 (by decide +kernel) v982974 v982975
theorem v245743 : checked 17 245743 = true := join 17 245743 (by decide +kernel) v491486 v491487
theorem v122871 : checked 16 122871 = true := join 16 122871 (by decide +kernel) v245742 v245743
theorem v61435 : checked 15 61435 = true := join 15 61435 (by decide +kernel) v122870 v122871
theorem v30717 : checked 14 30717 = true := join 14 30717 (by decide +kernel) v61434 v61435
theorem v15358 : checked 13 15358 = true := join 13 15358 (by decide +kernel) v30716 v30717
theorem v61436 : checked 15 61436 = true := by decide +kernel
theorem v122874 : checked 16 122874 = true := by decide +kernel
theorem v245750 : checked 17 245750 = true := by decide +kernel
theorem v491502 : checked 18 491502 = true := by decide +kernel
theorem v983006 : checked 19 983006 = true := by decide +kernel
theorem v1966014 : checked 20 1966014 = true := by decide +kernel
theorem v3932030 : checked 21 3932030 = true := by decide +kernel
theorem v7864062 : checked 22 7864062 = true := by decide +kernel
theorem v15728126 : checked 23 15728126 = true := by decide +kernel
theorem v31456254 : checked 24 31456254 = true := by decide +kernel
theorem v31456255 : checked 24 31456255 = true := by decide +kernel
theorem v15728127 : checked 23 15728127 = true := join 23 15728127 (by decide +kernel) v31456254 v31456255
theorem v7864063 : checked 22 7864063 = true := join 22 7864063 (by decide +kernel) v15728126 v15728127
theorem v3932031 : checked 21 3932031 = true := join 21 3932031 (by decide +kernel) v7864062 v7864063
theorem v1966015 : checked 20 1966015 = true := join 20 1966015 (by decide +kernel) v3932030 v3932031
theorem v983007 : checked 19 983007 = true := join 19 983007 (by decide +kernel) v1966014 v1966015
theorem v491503 : checked 18 491503 = true := join 18 491503 (by decide +kernel) v983006 v983007
theorem v245751 : checked 17 245751 = true := join 17 245751 (by decide +kernel) v491502 v491503
theorem v122875 : checked 16 122875 = true := join 16 122875 (by decide +kernel) v245750 v245751
theorem v61437 : checked 15 61437 = true := join 15 61437 (by decide +kernel) v122874 v122875
theorem v30718 : checked 14 30718 = true := join 14 30718 (by decide +kernel) v61436 v61437
theorem v122876 : checked 16 122876 = true := by decide +kernel
theorem v245754 : checked 17 245754 = true := by decide +kernel
theorem v491510 : checked 18 491510 = true := by decide +kernel
theorem v983022 : checked 19 983022 = true := by decide +kernel
theorem v1966046 : checked 20 1966046 = true := by decide +kernel
theorem v3932094 : checked 21 3932094 = true := by decide +kernel
theorem v7864190 : checked 22 7864190 = true := by decide +kernel
theorem v15728382 : checked 23 15728382 = true := by decide +kernel
theorem v31456766 : checked 24 31456766 = true := by decide +kernel
theorem v31456767 : checked 24 31456767 = true := by decide +kernel
theorem v15728383 : checked 23 15728383 = true := join 23 15728383 (by decide +kernel) v31456766 v31456767
theorem v7864191 : checked 22 7864191 = true := join 22 7864191 (by decide +kernel) v15728382 v15728383
theorem v3932095 : checked 21 3932095 = true := join 21 3932095 (by decide +kernel) v7864190 v7864191
theorem v1966047 : checked 20 1966047 = true := join 20 1966047 (by decide +kernel) v3932094 v3932095
theorem v983023 : checked 19 983023 = true := join 19 983023 (by decide +kernel) v1966046 v1966047
theorem v491511 : checked 18 491511 = true := join 18 491511 (by decide +kernel) v983022 v983023
theorem v245755 : checked 17 245755 = true := join 17 245755 (by decide +kernel) v491510 v491511
theorem v122877 : checked 16 122877 = true := join 16 122877 (by decide +kernel) v245754 v245755
theorem v61438 : checked 15 61438 = true := join 15 61438 (by decide +kernel) v122876 v122877
theorem v245756 : checked 17 245756 = true := by decide +kernel
theorem v491514 : checked 18 491514 = true := by decide +kernel
theorem v983030 : checked 19 983030 = true := by decide +kernel
theorem v1966062 : checked 20 1966062 = true := by decide +kernel
theorem v3932126 : checked 21 3932126 = true := by decide +kernel
theorem v7864254 : checked 22 7864254 = true := by decide +kernel
theorem v15728510 : checked 23 15728510 = true := by decide +kernel
theorem v15728511 : checked 23 15728511 = true := by decide +kernel
theorem v7864255 : checked 22 7864255 = true := join 22 7864255 (by decide +kernel) v15728510 v15728511
theorem v3932127 : checked 21 3932127 = true := join 21 3932127 (by decide +kernel) v7864254 v7864255
theorem v1966063 : checked 20 1966063 = true := join 20 1966063 (by decide +kernel) v3932126 v3932127
theorem v983031 : checked 19 983031 = true := join 19 983031 (by decide +kernel) v1966062 v1966063
theorem v491515 : checked 18 491515 = true := join 18 491515 (by decide +kernel) v983030 v983031
theorem v245757 : checked 17 245757 = true := join 17 245757 (by decide +kernel) v491514 v491515
theorem v122878 : checked 16 122878 = true := join 16 122878 (by decide +kernel) v245756 v245757
theorem v491516 : checked 18 491516 = true := by decide +kernel
theorem v983034 : checked 19 983034 = true := by decide +kernel
theorem v1966070 : checked 20 1966070 = true := by decide +kernel
theorem v3932142 : checked 21 3932142 = true := by decide +kernel
theorem v7864286 : checked 22 7864286 = true := by decide +kernel
theorem v7864287 : checked 22 7864287 = true := by decide +kernel
theorem v3932143 : checked 21 3932143 = true := join 21 3932143 (by decide +kernel) v7864286 v7864287
theorem v1966071 : checked 20 1966071 = true := join 20 1966071 (by decide +kernel) v3932142 v3932143
theorem v983035 : checked 19 983035 = true := join 19 983035 (by decide +kernel) v1966070 v1966071
theorem v491517 : checked 18 491517 = true := join 18 491517 (by decide +kernel) v983034 v983035
theorem v245758 : checked 17 245758 = true := join 17 245758 (by decide +kernel) v491516 v491517
theorem v983036 : checked 19 983036 = true := by decide +kernel
theorem v1966074 : checked 20 1966074 = true := by decide +kernel
theorem v3932150 : checked 21 3932150 = true := by decide +kernel
theorem v7864302 : checked 22 7864302 = true := by decide +kernel
theorem v7864303 : checked 22 7864303 = true := by decide +kernel
theorem v3932151 : checked 21 3932151 = true := join 21 3932151 (by decide +kernel) v7864302 v7864303
theorem v1966075 : checked 20 1966075 = true := join 20 1966075 (by decide +kernel) v3932150 v3932151
theorem v983037 : checked 19 983037 = true := join 19 983037 (by decide +kernel) v1966074 v1966075
theorem v491518 : checked 18 491518 = true := join 18 491518 (by decide +kernel) v983036 v983037
theorem v1966076 : checked 20 1966076 = true := by decide +kernel
theorem v3932154 : checked 21 3932154 = true := by decide +kernel
theorem v3932155 : checked 21 3932155 = true := by decide +kernel
theorem v1966077 : checked 20 1966077 = true := join 20 1966077 (by decide +kernel) v3932154 v3932155
theorem v983038 : checked 19 983038 = true := join 19 983038 (by decide +kernel) v1966076 v1966077
theorem v3932156 : checked 21 3932156 = true := by decide +kernel
theorem v7864314 : checked 22 7864314 = true := by decide +kernel
theorem v7864315 : checked 22 7864315 = true := by decide +kernel
theorem v3932157 : checked 21 3932157 = true := join 21 3932157 (by decide +kernel) v7864314 v7864315
theorem v1966078 : checked 20 1966078 = true := join 20 1966078 (by decide +kernel) v3932156 v3932157
theorem v3932158 : checked 21 3932158 = true := by decide +kernel
theorem v15728636 : checked 23 15728636 = true := by decide +kernel
theorem v15728637 : checked 23 15728637 = true := by decide +kernel
theorem v7864318 : checked 22 7864318 = true := join 22 7864318 (by decide +kernel) v15728636 v15728637
theorem v15728638 : checked 23 15728638 = true := by decide +kernel
theorem v31457278 : checked 24 31457278 = true := by decide +kernel
theorem v62914558 : checked 25 62914558 = true := by decide +kernel
theorem v125829118 : checked 26 125829118 = true := by decide +kernel
theorem v251658238 : checked 27 251658238 = true := by decide +kernel
theorem v503316478 : checked 28 503316478 = true := by decide +kernel
theorem v1006632958 : checked 29 1006632958 = true := by decide +kernel
theorem v2013265918 : checked 30 2013265918 = true := by decide +kernel
theorem v4026531838 : checked 31 4026531838 = true := by decide +kernel
theorem v8053063678 : checked 32 8053063678 = true := by decide +kernel
theorem v16106127358 : checked 33 16106127358 = true := by decide +kernel
theorem v32212254718 : checked 34 32212254718 = true := by decide +kernel
theorem v64424509438 : checked 35 64424509438 = true := by decide +kernel
theorem v128849018878 : checked 36 128849018878 = true := by decide +kernel
theorem v128849018879 : checked 36 128849018879 = true := by decide +kernel
theorem v64424509439 : checked 35 64424509439 = true := join 35 64424509439 (by decide +kernel) v128849018878 v128849018879
theorem v32212254719 : checked 34 32212254719 = true := join 34 32212254719 (by decide +kernel) v64424509438 v64424509439
theorem v16106127359 : checked 33 16106127359 = true := join 33 16106127359 (by decide +kernel) v32212254718 v32212254719
theorem v8053063679 : checked 32 8053063679 = true := join 32 8053063679 (by decide +kernel) v16106127358 v16106127359
theorem v4026531839 : checked 31 4026531839 = true := join 31 4026531839 (by decide +kernel) v8053063678 v8053063679
theorem v2013265919 : checked 30 2013265919 = true := join 30 2013265919 (by decide +kernel) v4026531838 v4026531839
theorem v1006632959 : checked 29 1006632959 = true := join 29 1006632959 (by decide +kernel) v2013265918 v2013265919
theorem v503316479 : checked 28 503316479 = true := join 28 503316479 (by decide +kernel) v1006632958 v1006632959
theorem v251658239 : checked 27 251658239 = true := join 27 251658239 (by decide +kernel) v503316478 v503316479
theorem v125829119 : checked 26 125829119 = true := join 26 125829119 (by decide +kernel) v251658238 v251658239
theorem v62914559 : checked 25 62914559 = true := join 25 62914559 (by decide +kernel) v125829118 v125829119
theorem v31457279 : checked 24 31457279 = true := join 24 31457279 (by decide +kernel) v62914558 v62914559
theorem v15728639 : checked 23 15728639 = true := join 23 15728639 (by decide +kernel) v31457278 v31457279
theorem v7864319 : checked 22 7864319 = true := join 22 7864319 (by decide +kernel) v15728638 v15728639
theorem v3932159 : checked 21 3932159 = true := join 21 3932159 (by decide +kernel) v7864318 v7864319
theorem v1966079 : checked 20 1966079 = true := join 20 1966079 (by decide +kernel) v3932158 v3932159
theorem v983039 : checked 19 983039 = true := join 19 983039 (by decide +kernel) v1966078 v1966079
theorem v491519 : checked 18 491519 = true := join 18 491519 (by decide +kernel) v983038 v983039
theorem v245759 : checked 17 245759 = true := join 17 245759 (by decide +kernel) v491518 v491519
theorem v122879 : checked 16 122879 = true := join 16 122879 (by decide +kernel) v245758 v245759
theorem v61439 : checked 15 61439 = true := join 15 61439 (by decide +kernel) v122878 v122879
theorem v30719 : checked 14 30719 = true := join 14 30719 (by decide +kernel) v61438 v61439
theorem v15359 : checked 13 15359 = true := join 13 15359 (by decide +kernel) v30718 v30719
theorem v7679 : checked 12 7679 = true := join 12 7679 (by decide +kernel) v15358 v15359
theorem v3839 : checked 11 3839 = true := join 11 3839 (by decide +kernel) v7678 v7679
theorem v1919 : checked 10 1919 = true := join 10 1919 (by decide +kernel) v3838 v3839
theorem v959 : checked 9 959 = true := join 9 959 (by decide +kernel) v1918 v1919
theorem v479 : checked 8 479 = true := join 8 479 (by decide +kernel) v958 v959
theorem v120 : checked 6 120 = true := by decide +kernel
theorem v242 : checked 7 242 = true := by decide +kernel
theorem v486 : checked 8 486 = true := by decide +kernel
theorem v974 : checked 9 974 = true := by decide +kernel
theorem v1950 : checked 10 1950 = true := by decide +kernel
theorem v3902 : checked 11 3902 = true := by decide +kernel
theorem v7806 : checked 12 7806 = true := by decide +kernel
theorem v15614 : checked 13 15614 = true := by decide +kernel
theorem v31230 : checked 14 31230 = true := by decide +kernel
theorem v62462 : checked 15 62462 = true := by decide +kernel
theorem v124926 : checked 16 124926 = true := by decide +kernel
theorem v249854 : checked 17 249854 = true := by decide +kernel
theorem v499710 : checked 18 499710 = true := by decide +kernel
theorem v999422 : checked 19 999422 = true := by decide +kernel
theorem v1998846 : checked 20 1998846 = true := by decide +kernel
theorem v3997694 : checked 21 3997694 = true := by decide +kernel
theorem v7995390 : checked 22 7995390 = true := by decide +kernel
theorem v15990782 : checked 23 15990782 = true := by decide +kernel
theorem v31981566 : checked 24 31981566 = true := by decide +kernel
theorem v31981567 : checked 24 31981567 = true := by decide +kernel
theorem v15990783 : checked 23 15990783 = true := join 23 15990783 (by decide +kernel) v31981566 v31981567
theorem v7995391 : checked 22 7995391 = true := join 22 7995391 (by decide +kernel) v15990782 v15990783
theorem v3997695 : checked 21 3997695 = true := join 21 3997695 (by decide +kernel) v7995390 v7995391
theorem v1998847 : checked 20 1998847 = true := join 20 1998847 (by decide +kernel) v3997694 v3997695
theorem v999423 : checked 19 999423 = true := join 19 999423 (by decide +kernel) v1998846 v1998847
theorem v499711 : checked 18 499711 = true := join 18 499711 (by decide +kernel) v999422 v999423
theorem v249855 : checked 17 249855 = true := join 17 249855 (by decide +kernel) v499710 v499711
theorem v124927 : checked 16 124927 = true := join 16 124927 (by decide +kernel) v249854 v249855
theorem v62463 : checked 15 62463 = true := join 15 62463 (by decide +kernel) v124926 v124927
theorem v31231 : checked 14 31231 = true := join 14 31231 (by decide +kernel) v62462 v62463
theorem v15615 : checked 13 15615 = true := join 13 15615 (by decide +kernel) v31230 v31231
theorem v7807 : checked 12 7807 = true := join 12 7807 (by decide +kernel) v15614 v15615
theorem v3903 : checked 11 3903 = true := join 11 3903 (by decide +kernel) v7806 v7807
theorem v1951 : checked 10 1951 = true := join 10 1951 (by decide +kernel) v3902 v3903
theorem v975 : checked 9 975 = true := join 9 975 (by decide +kernel) v1950 v1951
theorem v487 : checked 8 487 = true := join 8 487 (by decide +kernel) v974 v975
theorem v243 : checked 7 243 = true := join 7 243 (by decide +kernel) v486 v487
theorem v121 : checked 6 121 = true := join 6 121 (by decide +kernel) v242 v243
theorem v60 : checked 5 60 = true := join 5 60 (by decide +kernel) v120 v121

end Erdos789.Middle
