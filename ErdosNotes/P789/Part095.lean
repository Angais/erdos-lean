import ErdosNotes.P789.Input

set_option maxRecDepth 8192
set_option maxHeartbeats 0
namespace Erdos789

theorem v2024 : checked 10 2024 = true := by decide +kernel
theorem v4050 : checked 11 4050 = true := by decide +kernel
theorem v8102 : checked 12 8102 = true := by decide +kernel
theorem v16206 : checked 13 16206 = true := by decide +kernel
theorem v16207 : checked 13 16207 = true := by decide +kernel
theorem v8103 : checked 12 8103 = true := join 12 8103 (by decide +kernel) v16206 v16207
theorem v4051 : checked 11 4051 = true := join 11 4051 (by decide +kernel) v8102 v8103
theorem v2025 : checked 10 2025 = true := join 10 2025 (by decide +kernel) v4050 v4051
theorem v1012 : checked 9 1012 = true := join 9 1012 (by decide +kernel) v2024 v2025
theorem v4052 : checked 11 4052 = true := by decide +kernel
theorem v8106 : checked 12 8106 = true := by decide +kernel
theorem v16214 : checked 13 16214 = true := by decide +kernel
theorem v32430 : checked 14 32430 = true := by decide +kernel
theorem v64862 : checked 15 64862 = true := by decide +kernel
theorem v64863 : checked 15 64863 = true := by decide +kernel
theorem v32431 : checked 14 32431 = true := join 14 32431 (by decide +kernel) v64862 v64863
theorem v16215 : checked 13 16215 = true := join 13 16215 (by decide +kernel) v32430 v32431
theorem v8107 : checked 12 8107 = true := join 12 8107 (by decide +kernel) v16214 v16215
theorem v4053 : checked 11 4053 = true := join 11 4053 (by decide +kernel) v8106 v8107
theorem v2026 : checked 10 2026 = true := join 10 2026 (by decide +kernel) v4052 v4053
theorem v8108 : checked 12 8108 = true := by decide +kernel
theorem v16218 : checked 13 16218 = true := by decide +kernel
theorem v32438 : checked 14 32438 = true := by decide +kernel
theorem v64878 : checked 15 64878 = true := by decide +kernel
theorem v129758 : checked 16 129758 = true := by decide +kernel
theorem v259518 : checked 17 259518 = true := by decide +kernel
theorem v259519 : checked 17 259519 = true := by decide +kernel
theorem v129759 : checked 16 129759 = true := join 16 129759 (by decide +kernel) v259518 v259519
theorem v64879 : checked 15 64879 = true := join 15 64879 (by decide +kernel) v129758 v129759
theorem v32439 : checked 14 32439 = true := join 14 32439 (by decide +kernel) v64878 v64879
theorem v16219 : checked 13 16219 = true := join 13 16219 (by decide +kernel) v32438 v32439
theorem v8109 : checked 12 8109 = true := join 12 8109 (by decide +kernel) v16218 v16219
theorem v4054 : checked 11 4054 = true := join 11 4054 (by decide +kernel) v8108 v8109
theorem v16220 : checked 13 16220 = true := by decide +kernel
theorem v16221 : checked 13 16221 = true := by decide +kernel
theorem v8110 : checked 12 8110 = true := join 12 8110 (by decide +kernel) v16220 v16221
theorem v16222 : checked 13 16222 = true := by decide +kernel
theorem v32446 : checked 14 32446 = true := by decide +kernel
theorem v64894 : checked 15 64894 = true := by decide +kernel
theorem v129790 : checked 16 129790 = true := by decide +kernel
theorem v259582 : checked 17 259582 = true := by decide +kernel
theorem v1038332 : checked 19 1038332 = true := by decide +kernel
theorem v1038333 : checked 19 1038333 = true := by decide +kernel
theorem v519166 : checked 18 519166 = true := join 18 519166 (by decide +kernel) v1038332 v1038333
theorem v1038334 : checked 19 1038334 = true := by decide +kernel
theorem v2076670 : checked 20 2076670 = true := by decide +kernel
theorem v4153342 : checked 21 4153342 = true := by decide +kernel
theorem v8306686 : checked 22 8306686 = true := by decide +kernel
theorem v16613374 : checked 23 16613374 = true := by decide +kernel
theorem v33226750 : checked 24 33226750 = true := by decide +kernel
theorem v66453502 : checked 25 66453502 = true := by decide +kernel
theorem v132907006 : checked 26 132907006 = true := by decide +kernel
theorem v265814014 : checked 27 265814014 = true := by decide +kernel
theorem v531628030 : checked 28 531628030 = true := by decide +kernel
theorem v1063256062 : checked 29 1063256062 = true := by decide +kernel
theorem v2126512126 : checked 30 2126512126 = true := by decide +kernel
theorem v4253024254 : checked 31 4253024254 = true := by decide +kernel
theorem v8506048510 : checked 32 8506048510 = true := by decide +kernel
theorem v17012097022 : checked 33 17012097022 = true := by decide +kernel
theorem v34024194046 : checked 34 34024194046 = true := by decide +kernel
theorem v68048388094 : checked 35 68048388094 = true := by decide +kernel
theorem v136096776190 : checked 36 136096776190 = true := by decide +kernel
theorem v272193552382 : checked 37 272193552382 = true := by decide +kernel
theorem v544387104766 : checked 38 544387104766 = true := by decide +kernel
theorem v1088774209534 : checked 39 1088774209534 = true := by decide +kernel
theorem v2177548419070 : checked 40 2177548419070 = true := by decide +kernel
theorem v4355096838142 : checked 41 4355096838142 = true := by decide +kernel
theorem v8710193676286 : checked 42 8710193676286 = true := by decide +kernel
theorem v17420387352574 : checked 43 17420387352574 = true := by decide +kernel
theorem v17420387352575 : checked 43 17420387352575 = true := by decide +kernel
theorem v8710193676287 : checked 42 8710193676287 = true := join 42 8710193676287 (by decide +kernel) v17420387352574 v17420387352575
theorem v4355096838143 : checked 41 4355096838143 = true := join 41 4355096838143 (by decide +kernel) v8710193676286 v8710193676287
theorem v2177548419071 : checked 40 2177548419071 = true := join 40 2177548419071 (by decide +kernel) v4355096838142 v4355096838143
theorem v1088774209535 : checked 39 1088774209535 = true := join 39 1088774209535 (by decide +kernel) v2177548419070 v2177548419071
theorem v544387104767 : checked 38 544387104767 = true := join 38 544387104767 (by decide +kernel) v1088774209534 v1088774209535
theorem v272193552383 : checked 37 272193552383 = true := join 37 272193552383 (by decide +kernel) v544387104766 v544387104767
theorem v136096776191 : checked 36 136096776191 = true := join 36 136096776191 (by decide +kernel) v272193552382 v272193552383
theorem v68048388095 : checked 35 68048388095 = true := join 35 68048388095 (by decide +kernel) v136096776190 v136096776191
theorem v34024194047 : checked 34 34024194047 = true := join 34 34024194047 (by decide +kernel) v68048388094 v68048388095
theorem v17012097023 : checked 33 17012097023 = true := join 33 17012097023 (by decide +kernel) v34024194046 v34024194047
theorem v8506048511 : checked 32 8506048511 = true := join 32 8506048511 (by decide +kernel) v17012097022 v17012097023
theorem v4253024255 : checked 31 4253024255 = true := join 31 4253024255 (by decide +kernel) v8506048510 v8506048511
theorem v2126512127 : checked 30 2126512127 = true := join 30 2126512127 (by decide +kernel) v4253024254 v4253024255
theorem v1063256063 : checked 29 1063256063 = true := join 29 1063256063 (by decide +kernel) v2126512126 v2126512127
theorem v531628031 : checked 28 531628031 = true := join 28 531628031 (by decide +kernel) v1063256062 v1063256063
theorem v265814015 : checked 27 265814015 = true := join 27 265814015 (by decide +kernel) v531628030 v531628031
theorem v132907007 : checked 26 132907007 = true := join 26 132907007 (by decide +kernel) v265814014 v265814015
theorem v66453503 : checked 25 66453503 = true := join 25 66453503 (by decide +kernel) v132907006 v132907007
theorem v33226751 : checked 24 33226751 = true := join 24 33226751 (by decide +kernel) v66453502 v66453503
theorem v16613375 : checked 23 16613375 = true := join 23 16613375 (by decide +kernel) v33226750 v33226751
theorem v8306687 : checked 22 8306687 = true := join 22 8306687 (by decide +kernel) v16613374 v16613375
theorem v4153343 : checked 21 4153343 = true := join 21 4153343 (by decide +kernel) v8306686 v8306687
theorem v2076671 : checked 20 2076671 = true := join 20 2076671 (by decide +kernel) v4153342 v4153343
theorem v1038335 : checked 19 1038335 = true := join 19 1038335 (by decide +kernel) v2076670 v2076671
theorem v519167 : checked 18 519167 = true := join 18 519167 (by decide +kernel) v1038334 v1038335
theorem v259583 : checked 17 259583 = true := join 17 259583 (by decide +kernel) v519166 v519167
theorem v129791 : checked 16 129791 = true := join 16 129791 (by decide +kernel) v259582 v259583
theorem v64895 : checked 15 64895 = true := join 15 64895 (by decide +kernel) v129790 v129791
theorem v32447 : checked 14 32447 = true := join 14 32447 (by decide +kernel) v64894 v64895
theorem v16223 : checked 13 16223 = true := join 13 16223 (by decide +kernel) v32446 v32447
theorem v8111 : checked 12 8111 = true := join 12 8111 (by decide +kernel) v16222 v16223
theorem v4055 : checked 11 4055 = true := join 11 4055 (by decide +kernel) v8110 v8111
theorem v2027 : checked 10 2027 = true := join 10 2027 (by decide +kernel) v4054 v4055
theorem v1013 : checked 9 1013 = true := join 9 1013 (by decide +kernel) v2026 v2027
theorem v506 : checked 8 506 = true := join 8 506 (by decide +kernel) v1012 v1013
theorem v4056 : checked 11 4056 = true := by decide +kernel
theorem v8114 : checked 12 8114 = true := by decide +kernel
theorem v16230 : checked 13 16230 = true := by decide +kernel
theorem v32462 : checked 14 32462 = true := by decide +kernel
theorem v64926 : checked 15 64926 = true := by decide +kernel
theorem v129854 : checked 16 129854 = true := by decide +kernel
theorem v129855 : checked 16 129855 = true := by decide +kernel
theorem v64927 : checked 15 64927 = true := join 15 64927 (by decide +kernel) v129854 v129855
theorem v32463 : checked 14 32463 = true := join 14 32463 (by decide +kernel) v64926 v64927
theorem v16231 : checked 13 16231 = true := join 13 16231 (by decide +kernel) v32462 v32463
theorem v8115 : checked 12 8115 = true := join 12 8115 (by decide +kernel) v16230 v16231
theorem v4057 : checked 11 4057 = true := join 11 4057 (by decide +kernel) v8114 v8115
theorem v2028 : checked 10 2028 = true := join 10 2028 (by decide +kernel) v4056 v4057
theorem v8116 : checked 12 8116 = true := by decide +kernel
theorem v16234 : checked 13 16234 = true := by decide +kernel
theorem v32470 : checked 14 32470 = true := by decide +kernel
theorem v64942 : checked 15 64942 = true := by decide +kernel
theorem v64943 : checked 15 64943 = true := by decide +kernel
theorem v32471 : checked 14 32471 = true := join 14 32471 (by decide +kernel) v64942 v64943
theorem v16235 : checked 13 16235 = true := join 13 16235 (by decide +kernel) v32470 v32471
theorem v8117 : checked 12 8117 = true := join 12 8117 (by decide +kernel) v16234 v16235
theorem v4058 : checked 11 4058 = true := join 11 4058 (by decide +kernel) v8116 v8117
theorem v8118 : checked 12 8118 = true := by decide +kernel
theorem v16238 : checked 13 16238 = true := by decide +kernel
theorem v64956 : checked 15 64956 = true := by decide +kernel
theorem v64957 : checked 15 64957 = true := by decide +kernel
theorem v32478 : checked 14 32478 = true := join 14 32478 (by decide +kernel) v64956 v64957
theorem v129916 : checked 16 129916 = true := by decide +kernel
theorem v259834 : checked 17 259834 = true := by decide +kernel
theorem v519670 : checked 18 519670 = true := by decide +kernel
theorem v1039342 : checked 19 1039342 = true := by decide +kernel
theorem v1039343 : checked 19 1039343 = true := by decide +kernel
theorem v519671 : checked 18 519671 = true := join 18 519671 (by decide +kernel) v1039342 v1039343
theorem v259835 : checked 17 259835 = true := join 17 259835 (by decide +kernel) v519670 v519671
theorem v129917 : checked 16 129917 = true := join 16 129917 (by decide +kernel) v259834 v259835
theorem v64958 : checked 15 64958 = true := join 15 64958 (by decide +kernel) v129916 v129917
theorem v129918 : checked 16 129918 = true := by decide +kernel
theorem v259838 : checked 17 259838 = true := by decide +kernel
theorem v519678 : checked 18 519678 = true := by decide +kernel
theorem v1039358 : checked 19 1039358 = true := by decide +kernel
theorem v2078718 : checked 20 2078718 = true := by decide +kernel
theorem v4157438 : checked 21 4157438 = true := by decide +kernel
theorem v8314878 : checked 22 8314878 = true := by decide +kernel
theorem v16629758 : checked 23 16629758 = true := by decide +kernel
theorem v33259518 : checked 24 33259518 = true := by decide +kernel
theorem v66519038 : checked 25 66519038 = true := by decide +kernel
theorem v133038078 : checked 26 133038078 = true := by decide +kernel
theorem v266076158 : checked 27 266076158 = true := by decide +kernel
theorem v532152318 : checked 28 532152318 = true := by decide +kernel
theorem v1064304638 : checked 29 1064304638 = true := by decide +kernel
theorem v2128609278 : checked 30 2128609278 = true := by decide +kernel
theorem v4257218558 : checked 31 4257218558 = true := by decide +kernel
theorem v8514437118 : checked 32 8514437118 = true := by decide +kernel
theorem v17028874238 : checked 33 17028874238 = true := by decide +kernel
theorem v34057748478 : checked 34 34057748478 = true := by decide +kernel
theorem v68115496958 : checked 35 68115496958 = true := by decide +kernel
theorem v136230993918 : checked 36 136230993918 = true := by decide +kernel
theorem v272461987838 : checked 37 272461987838 = true := by decide +kernel
theorem v544923975678 : checked 38 544923975678 = true := by decide +kernel
theorem v1089847951358 : checked 39 1089847951358 = true := by decide +kernel
theorem v2179695902718 : checked 40 2179695902718 = true := by decide +kernel
theorem v4359391805438 : checked 41 4359391805438 = true := by decide +kernel
theorem v8718783610878 : checked 42 8718783610878 = true := by decide +kernel
theorem v8718783610879 : checked 42 8718783610879 = true := by decide +kernel
theorem v4359391805439 : checked 41 4359391805439 = true := join 41 4359391805439 (by decide +kernel) v8718783610878 v8718783610879
theorem v2179695902719 : checked 40 2179695902719 = true := join 40 2179695902719 (by decide +kernel) v4359391805438 v4359391805439
theorem v1089847951359 : checked 39 1089847951359 = true := join 39 1089847951359 (by decide +kernel) v2179695902718 v2179695902719
theorem v544923975679 : checked 38 544923975679 = true := join 38 544923975679 (by decide +kernel) v1089847951358 v1089847951359
theorem v272461987839 : checked 37 272461987839 = true := join 37 272461987839 (by decide +kernel) v544923975678 v544923975679
theorem v136230993919 : checked 36 136230993919 = true := join 36 136230993919 (by decide +kernel) v272461987838 v272461987839
theorem v68115496959 : checked 35 68115496959 = true := join 35 68115496959 (by decide +kernel) v136230993918 v136230993919
theorem v34057748479 : checked 34 34057748479 = true := join 34 34057748479 (by decide +kernel) v68115496958 v68115496959
theorem v17028874239 : checked 33 17028874239 = true := join 33 17028874239 (by decide +kernel) v34057748478 v34057748479
theorem v8514437119 : checked 32 8514437119 = true := join 32 8514437119 (by decide +kernel) v17028874238 v17028874239
theorem v4257218559 : checked 31 4257218559 = true := join 31 4257218559 (by decide +kernel) v8514437118 v8514437119
theorem v2128609279 : checked 30 2128609279 = true := join 30 2128609279 (by decide +kernel) v4257218558 v4257218559
theorem v1064304639 : checked 29 1064304639 = true := join 29 1064304639 (by decide +kernel) v2128609278 v2128609279
theorem v532152319 : checked 28 532152319 = true := join 28 532152319 (by decide +kernel) v1064304638 v1064304639
theorem v266076159 : checked 27 266076159 = true := join 27 266076159 (by decide +kernel) v532152318 v532152319
theorem v133038079 : checked 26 133038079 = true := join 26 133038079 (by decide +kernel) v266076158 v266076159
theorem v66519039 : checked 25 66519039 = true := join 25 66519039 (by decide +kernel) v133038078 v133038079
theorem v33259519 : checked 24 33259519 = true := join 24 33259519 (by decide +kernel) v66519038 v66519039
theorem v16629759 : checked 23 16629759 = true := join 23 16629759 (by decide +kernel) v33259518 v33259519
theorem v8314879 : checked 22 8314879 = true := join 22 8314879 (by decide +kernel) v16629758 v16629759
theorem v4157439 : checked 21 4157439 = true := join 21 4157439 (by decide +kernel) v8314878 v8314879
theorem v2078719 : checked 20 2078719 = true := join 20 2078719 (by decide +kernel) v4157438 v4157439
theorem v1039359 : checked 19 1039359 = true := join 19 1039359 (by decide +kernel) v2078718 v2078719
theorem v519679 : checked 18 519679 = true := join 18 519679 (by decide +kernel) v1039358 v1039359
theorem v259839 : checked 17 259839 = true := join 17 259839 (by decide +kernel) v519678 v519679
theorem v129919 : checked 16 129919 = true := join 16 129919 (by decide +kernel) v259838 v259839
theorem v64959 : checked 15 64959 = true := join 15 64959 (by decide +kernel) v129918 v129919
theorem v32479 : checked 14 32479 = true := join 14 32479 (by decide +kernel) v64958 v64959
theorem v16239 : checked 13 16239 = true := join 13 16239 (by decide +kernel) v32478 v32479
theorem v8119 : checked 12 8119 = true := join 12 8119 (by decide +kernel) v16238 v16239
theorem v4059 : checked 11 4059 = true := join 11 4059 (by decide +kernel) v8118 v8119
theorem v2029 : checked 10 2029 = true := join 10 2029 (by decide +kernel) v4058 v4059
theorem v1014 : checked 9 1014 = true := join 9 1014 (by decide +kernel) v2028 v2029

end Erdos789
