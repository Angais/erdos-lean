import ErdosNotes.P789.Input

set_option maxRecDepth 8192
set_option maxHeartbeats 0
namespace Erdos789

theorem v16106127356 : checked 33 16106127356 = true := by decide +kernel
theorem v32212254714 : checked 34 32212254714 = true := by decide +kernel
theorem v64424509430 : checked 35 64424509430 = true := by decide +kernel
theorem v128849018862 : checked 36 128849018862 = true := by decide +kernel
theorem v257698037726 : checked 37 257698037726 = true := by decide +kernel
theorem v515396075454 : checked 38 515396075454 = true := by decide +kernel
theorem v1030792150910 : checked 39 1030792150910 = true := by decide +kernel
theorem v2061584301822 : checked 40 2061584301822 = true := by decide +kernel
theorem v4123168603646 : checked 41 4123168603646 = true := by decide +kernel
theorem v8246337207294 : checked 42 8246337207294 = true := by decide +kernel
theorem v16492674414590 : checked 43 16492674414590 = true := by decide +kernel
theorem v32985348829182 : checked 44 32985348829182 = true := by decide +kernel
theorem v32985348829183 : checked 44 32985348829183 = true := by decide +kernel
theorem v16492674414591 : checked 43 16492674414591 = true := join 43 16492674414591 (by decide +kernel) v32985348829182 v32985348829183
theorem v8246337207295 : checked 42 8246337207295 = true := join 42 8246337207295 (by decide +kernel) v16492674414590 v16492674414591
theorem v4123168603647 : checked 41 4123168603647 = true := join 41 4123168603647 (by decide +kernel) v8246337207294 v8246337207295
theorem v2061584301823 : checked 40 2061584301823 = true := join 40 2061584301823 (by decide +kernel) v4123168603646 v4123168603647
theorem v1030792150911 : checked 39 1030792150911 = true := join 39 1030792150911 (by decide +kernel) v2061584301822 v2061584301823
theorem v515396075455 : checked 38 515396075455 = true := join 38 515396075455 (by decide +kernel) v1030792150910 v1030792150911
theorem v257698037727 : checked 37 257698037727 = true := join 37 257698037727 (by decide +kernel) v515396075454 v515396075455
theorem v128849018863 : checked 36 128849018863 = true := join 36 128849018863 (by decide +kernel) v257698037726 v257698037727
theorem v64424509431 : checked 35 64424509431 = true := join 35 64424509431 (by decide +kernel) v128849018862 v128849018863
theorem v32212254715 : checked 34 32212254715 = true := join 34 32212254715 (by decide +kernel) v64424509430 v64424509431
theorem v16106127357 : checked 33 16106127357 = true := join 33 16106127357 (by decide +kernel) v32212254714 v32212254715
theorem v8053063678 : checked 32 8053063678 = true := join 32 8053063678 (by decide +kernel) v16106127356 v16106127357
theorem v32212254716 : checked 34 32212254716 = true := by decide +kernel
theorem v64424509434 : checked 35 64424509434 = true := by decide +kernel
theorem v128849018870 : checked 36 128849018870 = true := by decide +kernel
theorem v257698037742 : checked 37 257698037742 = true := by decide +kernel
theorem v515396075486 : checked 38 515396075486 = true := by decide +kernel
theorem v1030792150974 : checked 39 1030792150974 = true := by decide +kernel
theorem v2061584301950 : checked 40 2061584301950 = true := by decide +kernel
theorem v4123168603902 : checked 41 4123168603902 = true := by decide +kernel
theorem v8246337207806 : checked 42 8246337207806 = true := by decide +kernel
theorem v16492674415614 : checked 43 16492674415614 = true := by decide +kernel
theorem v32985348831230 : checked 44 32985348831230 = true := by decide +kernel
theorem v65970697662462 : checked 45 65970697662462 = true := by decide +kernel
theorem v65970697662463 : checked 45 65970697662463 = true := by decide +kernel
theorem v32985348831231 : checked 44 32985348831231 = true := join 44 32985348831231 (by decide +kernel) v65970697662462 v65970697662463
theorem v16492674415615 : checked 43 16492674415615 = true := join 43 16492674415615 (by decide +kernel) v32985348831230 v32985348831231
theorem v8246337207807 : checked 42 8246337207807 = true := join 42 8246337207807 (by decide +kernel) v16492674415614 v16492674415615
theorem v4123168603903 : checked 41 4123168603903 = true := join 41 4123168603903 (by decide +kernel) v8246337207806 v8246337207807
theorem v2061584301951 : checked 40 2061584301951 = true := join 40 2061584301951 (by decide +kernel) v4123168603902 v4123168603903
theorem v1030792150975 : checked 39 1030792150975 = true := join 39 1030792150975 (by decide +kernel) v2061584301950 v2061584301951
theorem v515396075487 : checked 38 515396075487 = true := join 38 515396075487 (by decide +kernel) v1030792150974 v1030792150975
theorem v257698037743 : checked 37 257698037743 = true := join 37 257698037743 (by decide +kernel) v515396075486 v515396075487
theorem v128849018871 : checked 36 128849018871 = true := join 36 128849018871 (by decide +kernel) v257698037742 v257698037743
theorem v64424509435 : checked 35 64424509435 = true := join 35 64424509435 (by decide +kernel) v128849018870 v128849018871
theorem v32212254717 : checked 34 32212254717 = true := join 34 32212254717 (by decide +kernel) v64424509434 v64424509435
theorem v16106127358 : checked 33 16106127358 = true := join 33 16106127358 (by decide +kernel) v32212254716 v32212254717
theorem v64424509436 : checked 35 64424509436 = true := by decide +kernel
theorem v128849018874 : checked 36 128849018874 = true := by decide +kernel
theorem v257698037750 : checked 37 257698037750 = true := by decide +kernel
theorem v515396075502 : checked 38 515396075502 = true := by decide +kernel
theorem v1030792151006 : checked 39 1030792151006 = true := by decide +kernel
theorem v2061584302014 : checked 40 2061584302014 = true := by decide +kernel
theorem v4123168604030 : checked 41 4123168604030 = true := by decide +kernel
theorem v8246337208062 : checked 42 8246337208062 = true := by decide +kernel
theorem v16492674416126 : checked 43 16492674416126 = true := by decide +kernel
theorem v32985348832254 : checked 44 32985348832254 = true := by decide +kernel
theorem v32985348832255 : checked 44 32985348832255 = true := by decide +kernel
theorem v16492674416127 : checked 43 16492674416127 = true := join 43 16492674416127 (by decide +kernel) v32985348832254 v32985348832255
theorem v8246337208063 : checked 42 8246337208063 = true := join 42 8246337208063 (by decide +kernel) v16492674416126 v16492674416127
theorem v4123168604031 : checked 41 4123168604031 = true := join 41 4123168604031 (by decide +kernel) v8246337208062 v8246337208063
theorem v2061584302015 : checked 40 2061584302015 = true := join 40 2061584302015 (by decide +kernel) v4123168604030 v4123168604031
theorem v1030792151007 : checked 39 1030792151007 = true := join 39 1030792151007 (by decide +kernel) v2061584302014 v2061584302015
theorem v515396075503 : checked 38 515396075503 = true := join 38 515396075503 (by decide +kernel) v1030792151006 v1030792151007
theorem v257698037751 : checked 37 257698037751 = true := join 37 257698037751 (by decide +kernel) v515396075502 v515396075503
theorem v128849018875 : checked 36 128849018875 = true := join 36 128849018875 (by decide +kernel) v257698037750 v257698037751
theorem v64424509437 : checked 35 64424509437 = true := join 35 64424509437 (by decide +kernel) v128849018874 v128849018875
theorem v32212254718 : checked 34 32212254718 = true := join 34 32212254718 (by decide +kernel) v64424509436 v64424509437
theorem v128849018876 : checked 36 128849018876 = true := by decide +kernel
theorem v257698037754 : checked 37 257698037754 = true := by decide +kernel
theorem v515396075510 : checked 38 515396075510 = true := by decide +kernel
theorem v1030792151022 : checked 39 1030792151022 = true := by decide +kernel
theorem v2061584302046 : checked 40 2061584302046 = true := by decide +kernel
theorem v4123168604094 : checked 41 4123168604094 = true := by decide +kernel
theorem v8246337208190 : checked 42 8246337208190 = true := by decide +kernel
theorem v16492674416382 : checked 43 16492674416382 = true := by decide +kernel
theorem v32985348832766 : checked 44 32985348832766 = true := by decide +kernel
theorem v32985348832767 : checked 44 32985348832767 = true := by decide +kernel
theorem v16492674416383 : checked 43 16492674416383 = true := join 43 16492674416383 (by decide +kernel) v32985348832766 v32985348832767
theorem v8246337208191 : checked 42 8246337208191 = true := join 42 8246337208191 (by decide +kernel) v16492674416382 v16492674416383
theorem v4123168604095 : checked 41 4123168604095 = true := join 41 4123168604095 (by decide +kernel) v8246337208190 v8246337208191
theorem v2061584302047 : checked 40 2061584302047 = true := join 40 2061584302047 (by decide +kernel) v4123168604094 v4123168604095
theorem v1030792151023 : checked 39 1030792151023 = true := join 39 1030792151023 (by decide +kernel) v2061584302046 v2061584302047
theorem v515396075511 : checked 38 515396075511 = true := join 38 515396075511 (by decide +kernel) v1030792151022 v1030792151023
theorem v257698037755 : checked 37 257698037755 = true := join 37 257698037755 (by decide +kernel) v515396075510 v515396075511
theorem v128849018877 : checked 36 128849018877 = true := join 36 128849018877 (by decide +kernel) v257698037754 v257698037755
theorem v64424509438 : checked 35 64424509438 = true := join 35 64424509438 (by decide +kernel) v128849018876 v128849018877
theorem v257698037756 : checked 37 257698037756 = true := by decide +kernel
theorem v515396075514 : checked 38 515396075514 = true := by decide +kernel
theorem v1030792151030 : checked 39 1030792151030 = true := by decide +kernel
theorem v2061584302062 : checked 40 2061584302062 = true := by decide +kernel
theorem v4123168604126 : checked 41 4123168604126 = true := by decide +kernel
theorem v8246337208254 : checked 42 8246337208254 = true := by decide +kernel
theorem v16492674416510 : checked 43 16492674416510 = true := by decide +kernel
theorem v16492674416511 : checked 43 16492674416511 = true := by decide +kernel
theorem v8246337208255 : checked 42 8246337208255 = true := join 42 8246337208255 (by decide +kernel) v16492674416510 v16492674416511
theorem v4123168604127 : checked 41 4123168604127 = true := join 41 4123168604127 (by decide +kernel) v8246337208254 v8246337208255
theorem v2061584302063 : checked 40 2061584302063 = true := join 40 2061584302063 (by decide +kernel) v4123168604126 v4123168604127
theorem v1030792151031 : checked 39 1030792151031 = true := join 39 1030792151031 (by decide +kernel) v2061584302062 v2061584302063
theorem v515396075515 : checked 38 515396075515 = true := join 38 515396075515 (by decide +kernel) v1030792151030 v1030792151031
theorem v257698037757 : checked 37 257698037757 = true := join 37 257698037757 (by decide +kernel) v515396075514 v515396075515
theorem v128849018878 : checked 36 128849018878 = true := join 36 128849018878 (by decide +kernel) v257698037756 v257698037757
theorem v515396075516 : checked 38 515396075516 = true := by decide +kernel
theorem v1030792151034 : checked 39 1030792151034 = true := by decide +kernel
theorem v2061584302070 : checked 40 2061584302070 = true := by decide +kernel
theorem v4123168604142 : checked 41 4123168604142 = true := by decide +kernel
theorem v8246337208286 : checked 42 8246337208286 = true := by decide +kernel
theorem v16492674416574 : checked 43 16492674416574 = true := by decide +kernel
theorem v32985348833150 : checked 44 32985348833150 = true := by decide +kernel
theorem v32985348833151 : checked 44 32985348833151 = true := by decide +kernel
theorem v16492674416575 : checked 43 16492674416575 = true := join 43 16492674416575 (by decide +kernel) v32985348833150 v32985348833151
theorem v8246337208287 : checked 42 8246337208287 = true := join 42 8246337208287 (by decide +kernel) v16492674416574 v16492674416575
theorem v4123168604143 : checked 41 4123168604143 = true := join 41 4123168604143 (by decide +kernel) v8246337208286 v8246337208287
theorem v2061584302071 : checked 40 2061584302071 = true := join 40 2061584302071 (by decide +kernel) v4123168604142 v4123168604143
theorem v1030792151035 : checked 39 1030792151035 = true := join 39 1030792151035 (by decide +kernel) v2061584302070 v2061584302071
theorem v515396075517 : checked 38 515396075517 = true := join 38 515396075517 (by decide +kernel) v1030792151034 v1030792151035
theorem v257698037758 : checked 37 257698037758 = true := join 37 257698037758 (by decide +kernel) v515396075516 v515396075517
theorem v1030792151036 : checked 39 1030792151036 = true := by decide +kernel
theorem v2061584302074 : checked 40 2061584302074 = true := by decide +kernel
theorem v4123168604150 : checked 41 4123168604150 = true := by decide +kernel
theorem v8246337208302 : checked 42 8246337208302 = true := by decide +kernel
theorem v16492674416606 : checked 43 16492674416606 = true := by decide +kernel
theorem v16492674416607 : checked 43 16492674416607 = true := by decide +kernel
theorem v8246337208303 : checked 42 8246337208303 = true := join 42 8246337208303 (by decide +kernel) v16492674416606 v16492674416607
theorem v4123168604151 : checked 41 4123168604151 = true := join 41 4123168604151 (by decide +kernel) v8246337208302 v8246337208303
theorem v2061584302075 : checked 40 2061584302075 = true := join 40 2061584302075 (by decide +kernel) v4123168604150 v4123168604151
theorem v1030792151037 : checked 39 1030792151037 = true := join 39 1030792151037 (by decide +kernel) v2061584302074 v2061584302075
theorem v515396075518 : checked 38 515396075518 = true := join 38 515396075518 (by decide +kernel) v1030792151036 v1030792151037
theorem v2061584302076 : checked 40 2061584302076 = true := by decide +kernel
theorem v4123168604154 : checked 41 4123168604154 = true := by decide +kernel
theorem v8246337208310 : checked 42 8246337208310 = true := by decide +kernel
theorem v16492674416622 : checked 43 16492674416622 = true := by decide +kernel
theorem v32985348833246 : checked 44 32985348833246 = true := by decide +kernel
theorem v32985348833247 : checked 44 32985348833247 = true := by decide +kernel
theorem v16492674416623 : checked 43 16492674416623 = true := join 43 16492674416623 (by decide +kernel) v32985348833246 v32985348833247
theorem v8246337208311 : checked 42 8246337208311 = true := join 42 8246337208311 (by decide +kernel) v16492674416622 v16492674416623
theorem v4123168604155 : checked 41 4123168604155 = true := join 41 4123168604155 (by decide +kernel) v8246337208310 v8246337208311
theorem v2061584302077 : checked 40 2061584302077 = true := join 40 2061584302077 (by decide +kernel) v4123168604154 v4123168604155
theorem v1030792151038 : checked 39 1030792151038 = true := join 39 1030792151038 (by decide +kernel) v2061584302076 v2061584302077
theorem v4123168604156 : checked 41 4123168604156 = true := by decide +kernel
theorem v8246337208314 : checked 42 8246337208314 = true := by decide +kernel
theorem v16492674416630 : checked 43 16492674416630 = true := by decide +kernel
theorem v32985348833262 : checked 44 32985348833262 = true := by decide +kernel
theorem v65970697666526 : checked 45 65970697666526 = true := by decide +kernel
theorem v65970697666527 : checked 45 65970697666527 = true := by decide +kernel
theorem v32985348833263 : checked 44 32985348833263 = true := join 44 32985348833263 (by decide +kernel) v65970697666526 v65970697666527
theorem v16492674416631 : checked 43 16492674416631 = true := join 43 16492674416631 (by decide +kernel) v32985348833262 v32985348833263
theorem v8246337208315 : checked 42 8246337208315 = true := join 42 8246337208315 (by decide +kernel) v16492674416630 v16492674416631
theorem v4123168604157 : checked 41 4123168604157 = true := join 41 4123168604157 (by decide +kernel) v8246337208314 v8246337208315
theorem v2061584302078 : checked 40 2061584302078 = true := join 40 2061584302078 (by decide +kernel) v4123168604156 v4123168604157
theorem v8246337208316 : checked 42 8246337208316 = true := by decide +kernel
theorem v16492674416634 : checked 43 16492674416634 = true := by decide +kernel
theorem v32985348833270 : checked 44 32985348833270 = true := by decide +kernel
theorem v32985348833271 : checked 44 32985348833271 = true := by decide +kernel
theorem v16492674416635 : checked 43 16492674416635 = true := join 43 16492674416635 (by decide +kernel) v32985348833270 v32985348833271
theorem v8246337208317 : checked 42 8246337208317 = true := join 42 8246337208317 (by decide +kernel) v16492674416634 v16492674416635
theorem v4123168604158 : checked 41 4123168604158 = true := join 41 4123168604158 (by decide +kernel) v8246337208316 v8246337208317
theorem v16492674416636 : checked 43 16492674416636 = true := by decide +kernel
theorem v32985348833274 : checked 44 32985348833274 = true := by decide +kernel
theorem v65970697666550 : checked 45 65970697666550 = true := by decide +kernel
theorem v65970697666551 : checked 45 65970697666551 = true := by decide +kernel
theorem v32985348833275 : checked 44 32985348833275 = true := join 44 32985348833275 (by decide +kernel) v65970697666550 v65970697666551
theorem v16492674416637 : checked 43 16492674416637 = true := join 43 16492674416637 (by decide +kernel) v32985348833274 v32985348833275
theorem v8246337208318 : checked 42 8246337208318 = true := join 42 8246337208318 (by decide +kernel) v16492674416636 v16492674416637
theorem v32985348833276 : checked 44 32985348833276 = true := by decide +kernel
theorem v65970697666554 : checked 45 65970697666554 = true := by decide +kernel
theorem v65970697666555 : checked 45 65970697666555 = true := by decide +kernel
theorem v32985348833277 : checked 44 32985348833277 = true := join 44 32985348833277 (by decide +kernel) v65970697666554 v65970697666555
theorem v16492674416638 : checked 43 16492674416638 = true := join 43 16492674416638 (by decide +kernel) v32985348833276 v32985348833277
theorem v65970697666556 : checked 45 65970697666556 = true := by decide +kernel
theorem v131941395333114 : checked 46 131941395333114 = true := by decide +kernel
theorem v131941395333115 : checked 46 131941395333115 = true := by decide +kernel
theorem v65970697666557 : checked 45 65970697666557 = true := join 45 65970697666557 (by decide +kernel) v131941395333114 v131941395333115
theorem v32985348833278 : checked 44 32985348833278 = true := join 44 32985348833278 (by decide +kernel) v65970697666556 v65970697666557
theorem v65970697666558 : checked 45 65970697666558 = true := by decide +kernel
theorem v131941395333118 : checked 46 131941395333118 = true := by decide +kernel
theorem v263882790666238 : checked 47 263882790666238 = true := by decide +kernel
theorem v527765581332478 : checked 48 527765581332478 = true := by decide +kernel
theorem v1055531162664958 : checked 49 1055531162664958 = true := by decide +kernel
theorem v2111062325329918 : checked 50 2111062325329918 = true := by decide +kernel
theorem v4222124650659838 : checked 51 4222124650659838 = true := by decide +kernel
theorem v8444249301319678 : checked 52 8444249301319678 = true := by decide +kernel
theorem v16888498602639358 : checked 53 16888498602639358 = true := by decide +kernel
theorem v33776997205278718 : checked 54 33776997205278718 = true := by decide +kernel
theorem v33776997205278719 : checked 54 33776997205278719 = true := by decide +kernel
theorem v16888498602639359 : checked 53 16888498602639359 = true := join 53 16888498602639359 (by decide +kernel) v33776997205278718 v33776997205278719
theorem v8444249301319679 : checked 52 8444249301319679 = true := join 52 8444249301319679 (by decide +kernel) v16888498602639358 v16888498602639359
theorem v4222124650659839 : checked 51 4222124650659839 = true := join 51 4222124650659839 (by decide +kernel) v8444249301319678 v8444249301319679
theorem v2111062325329919 : checked 50 2111062325329919 = true := join 50 2111062325329919 (by decide +kernel) v4222124650659838 v4222124650659839
theorem v1055531162664959 : checked 49 1055531162664959 = true := join 49 1055531162664959 (by decide +kernel) v2111062325329918 v2111062325329919
theorem v527765581332479 : checked 48 527765581332479 = true := join 48 527765581332479 (by decide +kernel) v1055531162664958 v1055531162664959
theorem v263882790666239 : checked 47 263882790666239 = true := join 47 263882790666239 (by decide +kernel) v527765581332478 v527765581332479
theorem v131941395333119 : checked 46 131941395333119 = true := join 46 131941395333119 (by decide +kernel) v263882790666238 v263882790666239
theorem v65970697666559 : checked 45 65970697666559 = true := join 45 65970697666559 (by decide +kernel) v131941395333118 v131941395333119
theorem v32985348833279 : checked 44 32985348833279 = true := join 44 32985348833279 (by decide +kernel) v65970697666558 v65970697666559
theorem v16492674416639 : checked 43 16492674416639 = true := join 43 16492674416639 (by decide +kernel) v32985348833278 v32985348833279
theorem v8246337208319 : checked 42 8246337208319 = true := join 42 8246337208319 (by decide +kernel) v16492674416638 v16492674416639
theorem v4123168604159 : checked 41 4123168604159 = true := join 41 4123168604159 (by decide +kernel) v8246337208318 v8246337208319
theorem v2061584302079 : checked 40 2061584302079 = true := join 40 2061584302079 (by decide +kernel) v4123168604158 v4123168604159
theorem v1030792151039 : checked 39 1030792151039 = true := join 39 1030792151039 (by decide +kernel) v2061584302078 v2061584302079
theorem v515396075519 : checked 38 515396075519 = true := join 38 515396075519 (by decide +kernel) v1030792151038 v1030792151039
theorem v257698037759 : checked 37 257698037759 = true := join 37 257698037759 (by decide +kernel) v515396075518 v515396075519
theorem v128849018879 : checked 36 128849018879 = true := join 36 128849018879 (by decide +kernel) v257698037758 v257698037759
theorem v64424509439 : checked 35 64424509439 = true := join 35 64424509439 (by decide +kernel) v128849018878 v128849018879
theorem v32212254719 : checked 34 32212254719 = true := join 34 32212254719 (by decide +kernel) v64424509438 v64424509439
theorem v16106127359 : checked 33 16106127359 = true := join 33 16106127359 (by decide +kernel) v32212254718 v32212254719
theorem v240 : checked 7 240 = true := by decide +kernel
theorem v482 : checked 8 482 = true := by decide +kernel
theorem v966 : checked 9 966 = true := by decide +kernel
theorem v1934 : checked 10 1934 = true := by decide +kernel
theorem v3870 : checked 11 3870 = true := by decide +kernel
theorem v7742 : checked 12 7742 = true := by decide +kernel
theorem v15486 : checked 13 15486 = true := by decide +kernel
theorem v30974 : checked 14 30974 = true := by decide +kernel
theorem v61950 : checked 15 61950 = true := by decide +kernel
theorem v123902 : checked 16 123902 = true := by decide +kernel
theorem v247806 : checked 17 247806 = true := by decide +kernel
theorem v495614 : checked 18 495614 = true := by decide +kernel
theorem v991230 : checked 19 991230 = true := by decide +kernel
theorem v1982462 : checked 20 1982462 = true := by decide +kernel
theorem v3964926 : checked 21 3964926 = true := by decide +kernel
theorem v7929854 : checked 22 7929854 = true := by decide +kernel
theorem v15859710 : checked 23 15859710 = true := by decide +kernel
theorem v31719422 : checked 24 31719422 = true := by decide +kernel
theorem v31719423 : checked 24 31719423 = true := by decide +kernel
theorem v15859711 : checked 23 15859711 = true := join 23 15859711 (by decide +kernel) v31719422 v31719423
theorem v7929855 : checked 22 7929855 = true := join 22 7929855 (by decide +kernel) v15859710 v15859711
theorem v3964927 : checked 21 3964927 = true := join 21 3964927 (by decide +kernel) v7929854 v7929855
theorem v1982463 : checked 20 1982463 = true := join 20 1982463 (by decide +kernel) v3964926 v3964927
theorem v991231 : checked 19 991231 = true := join 19 991231 (by decide +kernel) v1982462 v1982463
theorem v495615 : checked 18 495615 = true := join 18 495615 (by decide +kernel) v991230 v991231
theorem v247807 : checked 17 247807 = true := join 17 247807 (by decide +kernel) v495614 v495615
theorem v123903 : checked 16 123903 = true := join 16 123903 (by decide +kernel) v247806 v247807
theorem v61951 : checked 15 61951 = true := join 15 61951 (by decide +kernel) v123902 v123903
theorem v30975 : checked 14 30975 = true := join 14 30975 (by decide +kernel) v61950 v61951
theorem v15487 : checked 13 15487 = true := join 13 15487 (by decide +kernel) v30974 v30975
theorem v7743 : checked 12 7743 = true := join 12 7743 (by decide +kernel) v15486 v15487
theorem v3871 : checked 11 3871 = true := join 11 3871 (by decide +kernel) v7742 v7743
theorem v1935 : checked 10 1935 = true := join 10 1935 (by decide +kernel) v3870 v3871
theorem v967 : checked 9 967 = true := join 9 967 (by decide +kernel) v1934 v1935
theorem v483 : checked 8 483 = true := join 8 483 (by decide +kernel) v966 v967
theorem v241 : checked 7 241 = true := join 7 241 (by decide +kernel) v482 v483
theorem v120 : checked 6 120 = true := join 6 120 (by decide +kernel) v240 v241

end Erdos789
