import ErdosNotes.P789.Middle.Core

set_option maxRecDepth 8192
set_option maxHeartbeats 0
namespace Erdos789.Middle

theorem v32760 : checked 14 32760 = true := by decide +kernel
theorem v65522 : checked 15 65522 = true := by decide +kernel
theorem v131046 : checked 16 131046 = true := by decide +kernel
theorem v262094 : checked 17 262094 = true := by decide +kernel
theorem v524190 : checked 18 524190 = true := by decide +kernel
theorem v524191 : checked 18 524191 = true := by decide +kernel
theorem v262095 : checked 17 262095 = true := join 17 262095 (by decide +kernel) v524190 v524191
theorem v131047 : checked 16 131047 = true := join 16 131047 (by decide +kernel) v262094 v262095
theorem v65523 : checked 15 65523 = true := join 15 65523 (by decide +kernel) v131046 v131047
theorem v32761 : checked 14 32761 = true := join 14 32761 (by decide +kernel) v65522 v65523
theorem v16380 : checked 13 16380 = true := join 13 16380 (by decide +kernel) v32760 v32761
theorem v65524 : checked 15 65524 = true := by decide +kernel
theorem v131050 : checked 16 131050 = true := by decide +kernel
theorem v131051 : checked 16 131051 = true := by decide +kernel
theorem v65525 : checked 15 65525 = true := join 15 65525 (by decide +kernel) v131050 v131051
theorem v32762 : checked 14 32762 = true := join 14 32762 (by decide +kernel) v65524 v65525
theorem v131052 : checked 16 131052 = true := by decide +kernel
theorem v262106 : checked 17 262106 = true := by decide +kernel
theorem v524214 : checked 18 524214 = true := by decide +kernel
theorem v1048430 : checked 19 1048430 = true := by decide +kernel
theorem v2096862 : checked 20 2096862 = true := by decide +kernel
theorem v2096863 : checked 20 2096863 = true := by decide +kernel
theorem v1048431 : checked 19 1048431 = true := join 19 1048431 (by decide +kernel) v2096862 v2096863
theorem v524215 : checked 18 524215 = true := join 18 524215 (by decide +kernel) v1048430 v1048431
theorem v262107 : checked 17 262107 = true := join 17 262107 (by decide +kernel) v524214 v524215
theorem v131053 : checked 16 131053 = true := join 16 131053 (by decide +kernel) v262106 v262107
theorem v65526 : checked 15 65526 = true := join 15 65526 (by decide +kernel) v131052 v131053
theorem v131054 : checked 16 131054 = true := by decide +kernel
theorem v262110 : checked 17 262110 = true := by decide +kernel
theorem v524222 : checked 18 524222 = true := by decide +kernel
theorem v1048446 : checked 19 1048446 = true := by decide +kernel
theorem v2096894 : checked 20 2096894 = true := by decide +kernel
theorem v4193790 : checked 21 4193790 = true := by decide +kernel
theorem v8387582 : checked 22 8387582 = true := by decide +kernel
theorem v16775166 : checked 23 16775166 = true := by decide +kernel
theorem v33550334 : checked 24 33550334 = true := by decide +kernel
theorem v67100670 : checked 25 67100670 = true := by decide +kernel
theorem v134201342 : checked 26 134201342 = true := by decide +kernel
theorem v268402686 : checked 27 268402686 = true := by decide +kernel
theorem v536805374 : checked 28 536805374 = true := by decide +kernel
theorem v1073610750 : checked 29 1073610750 = true := by decide +kernel
theorem v2147221502 : checked 30 2147221502 = true := by decide +kernel
theorem v4294443006 : checked 31 4294443006 = true := by decide +kernel
theorem v8588886014 : checked 32 8588886014 = true := by decide +kernel
theorem v17177772030 : checked 33 17177772030 = true := by decide +kernel
theorem v34355544062 : checked 34 34355544062 = true := by decide +kernel
theorem v34355544063 : checked 34 34355544063 = true := by decide +kernel
theorem v17177772031 : checked 33 17177772031 = true := join 33 17177772031 (by decide +kernel) v34355544062 v34355544063
theorem v8588886015 : checked 32 8588886015 = true := join 32 8588886015 (by decide +kernel) v17177772030 v17177772031
theorem v4294443007 : checked 31 4294443007 = true := join 31 4294443007 (by decide +kernel) v8588886014 v8588886015
theorem v2147221503 : checked 30 2147221503 = true := join 30 2147221503 (by decide +kernel) v4294443006 v4294443007
theorem v1073610751 : checked 29 1073610751 = true := join 29 1073610751 (by decide +kernel) v2147221502 v2147221503
theorem v536805375 : checked 28 536805375 = true := join 28 536805375 (by decide +kernel) v1073610750 v1073610751
theorem v268402687 : checked 27 268402687 = true := join 27 268402687 (by decide +kernel) v536805374 v536805375
theorem v134201343 : checked 26 134201343 = true := join 26 134201343 (by decide +kernel) v268402686 v268402687
theorem v67100671 : checked 25 67100671 = true := join 25 67100671 (by decide +kernel) v134201342 v134201343
theorem v33550335 : checked 24 33550335 = true := join 24 33550335 (by decide +kernel) v67100670 v67100671
theorem v16775167 : checked 23 16775167 = true := join 23 16775167 (by decide +kernel) v33550334 v33550335
theorem v8387583 : checked 22 8387583 = true := join 22 8387583 (by decide +kernel) v16775166 v16775167
theorem v4193791 : checked 21 4193791 = true := join 21 4193791 (by decide +kernel) v8387582 v8387583
theorem v2096895 : checked 20 2096895 = true := join 20 2096895 (by decide +kernel) v4193790 v4193791
theorem v1048447 : checked 19 1048447 = true := join 19 1048447 (by decide +kernel) v2096894 v2096895
theorem v524223 : checked 18 524223 = true := join 18 524223 (by decide +kernel) v1048446 v1048447
theorem v262111 : checked 17 262111 = true := join 17 262111 (by decide +kernel) v524222 v524223
theorem v131055 : checked 16 131055 = true := join 16 131055 (by decide +kernel) v262110 v262111
theorem v65527 : checked 15 65527 = true := join 15 65527 (by decide +kernel) v131054 v131055
theorem v32763 : checked 14 32763 = true := join 14 32763 (by decide +kernel) v65526 v65527
theorem v16381 : checked 13 16381 = true := join 13 16381 (by decide +kernel) v32762 v32763
theorem v8190 : checked 12 8190 = true := join 12 8190 (by decide +kernel) v16380 v16381
theorem v65528 : checked 15 65528 = true := by decide +kernel
theorem v131058 : checked 16 131058 = true := by decide +kernel
theorem v131059 : checked 16 131059 = true := by decide +kernel
theorem v65529 : checked 15 65529 = true := join 15 65529 (by decide +kernel) v131058 v131059
theorem v32764 : checked 14 32764 = true := join 14 32764 (by decide +kernel) v65528 v65529
theorem v65530 : checked 15 65530 = true := by decide +kernel
theorem v131062 : checked 16 131062 = true := by decide +kernel
theorem v262126 : checked 17 262126 = true := by decide +kernel
theorem v524254 : checked 18 524254 = true := by decide +kernel
theorem v1048510 : checked 19 1048510 = true := by decide +kernel
theorem v2097022 : checked 20 2097022 = true := by decide +kernel
theorem v4194046 : checked 21 4194046 = true := by decide +kernel
theorem v8388094 : checked 22 8388094 = true := by decide +kernel
theorem v16776190 : checked 23 16776190 = true := by decide +kernel
theorem v33552382 : checked 24 33552382 = true := by decide +kernel
theorem v67104766 : checked 25 67104766 = true := by decide +kernel
theorem v134209534 : checked 26 134209534 = true := by decide +kernel
theorem v268419070 : checked 27 268419070 = true := by decide +kernel
theorem v536838142 : checked 28 536838142 = true := by decide +kernel
theorem v1073676286 : checked 29 1073676286 = true := by decide +kernel
theorem v2147352574 : checked 30 2147352574 = true := by decide +kernel
theorem v4294705150 : checked 31 4294705150 = true := by decide +kernel
theorem v8589410302 : checked 32 8589410302 = true := by decide +kernel
theorem v17178820606 : checked 33 17178820606 = true := by decide +kernel
theorem v34357641214 : checked 34 34357641214 = true := by decide +kernel
theorem v68715282430 : checked 35 68715282430 = true := by decide +kernel
theorem v68715282431 : checked 35 68715282431 = true := by decide +kernel
theorem v34357641215 : checked 34 34357641215 = true := join 34 34357641215 (by decide +kernel) v68715282430 v68715282431
theorem v17178820607 : checked 33 17178820607 = true := join 33 17178820607 (by decide +kernel) v34357641214 v34357641215
theorem v8589410303 : checked 32 8589410303 = true := join 32 8589410303 (by decide +kernel) v17178820606 v17178820607
theorem v4294705151 : checked 31 4294705151 = true := join 31 4294705151 (by decide +kernel) v8589410302 v8589410303
theorem v2147352575 : checked 30 2147352575 = true := join 30 2147352575 (by decide +kernel) v4294705150 v4294705151
theorem v1073676287 : checked 29 1073676287 = true := join 29 1073676287 (by decide +kernel) v2147352574 v2147352575
theorem v536838143 : checked 28 536838143 = true := join 28 536838143 (by decide +kernel) v1073676286 v1073676287
theorem v268419071 : checked 27 268419071 = true := join 27 268419071 (by decide +kernel) v536838142 v536838143
theorem v134209535 : checked 26 134209535 = true := join 26 134209535 (by decide +kernel) v268419070 v268419071
theorem v67104767 : checked 25 67104767 = true := join 25 67104767 (by decide +kernel) v134209534 v134209535
theorem v33552383 : checked 24 33552383 = true := join 24 33552383 (by decide +kernel) v67104766 v67104767
theorem v16776191 : checked 23 16776191 = true := join 23 16776191 (by decide +kernel) v33552382 v33552383
theorem v8388095 : checked 22 8388095 = true := join 22 8388095 (by decide +kernel) v16776190 v16776191
theorem v4194047 : checked 21 4194047 = true := join 21 4194047 (by decide +kernel) v8388094 v8388095
theorem v2097023 : checked 20 2097023 = true := join 20 2097023 (by decide +kernel) v4194046 v4194047
theorem v1048511 : checked 19 1048511 = true := join 19 1048511 (by decide +kernel) v2097022 v2097023
theorem v524255 : checked 18 524255 = true := join 18 524255 (by decide +kernel) v1048510 v1048511
theorem v262127 : checked 17 262127 = true := join 17 262127 (by decide +kernel) v524254 v524255
theorem v131063 : checked 16 131063 = true := join 16 131063 (by decide +kernel) v262126 v262127
theorem v65531 : checked 15 65531 = true := join 15 65531 (by decide +kernel) v131062 v131063
theorem v32765 : checked 14 32765 = true := join 14 32765 (by decide +kernel) v65530 v65531
theorem v16382 : checked 13 16382 = true := join 13 16382 (by decide +kernel) v32764 v32765
theorem v131064 : checked 16 131064 = true := by decide +kernel
theorem v131065 : checked 16 131065 = true := by decide +kernel
theorem v65532 : checked 15 65532 = true := join 15 65532 (by decide +kernel) v131064 v131065
theorem v131066 : checked 16 131066 = true := by decide +kernel
theorem v262134 : checked 17 262134 = true := by decide +kernel
theorem v524270 : checked 18 524270 = true := by decide +kernel
theorem v1048542 : checked 19 1048542 = true := by decide +kernel
theorem v2097086 : checked 20 2097086 = true := by decide +kernel
theorem v4194174 : checked 21 4194174 = true := by decide +kernel
theorem v8388350 : checked 22 8388350 = true := by decide +kernel
theorem v16776702 : checked 23 16776702 = true := by decide +kernel
theorem v33553406 : checked 24 33553406 = true := by decide +kernel
theorem v67106814 : checked 25 67106814 = true := by decide +kernel
theorem v134213630 : checked 26 134213630 = true := by decide +kernel
theorem v268427262 : checked 27 268427262 = true := by decide +kernel
theorem v536854526 : checked 28 536854526 = true := by decide +kernel
theorem v1073709054 : checked 29 1073709054 = true := by decide +kernel
theorem v2147418110 : checked 30 2147418110 = true := by decide +kernel
theorem v4294836222 : checked 31 4294836222 = true := by decide +kernel
theorem v8589672446 : checked 32 8589672446 = true := by decide +kernel
theorem v17179344894 : checked 33 17179344894 = true := by decide +kernel
theorem v34358689790 : checked 34 34358689790 = true := by decide +kernel
theorem v68717379582 : checked 35 68717379582 = true := by decide +kernel
theorem v68717379583 : checked 35 68717379583 = true := by decide +kernel
theorem v34358689791 : checked 34 34358689791 = true := join 34 34358689791 (by decide +kernel) v68717379582 v68717379583
theorem v17179344895 : checked 33 17179344895 = true := join 33 17179344895 (by decide +kernel) v34358689790 v34358689791
theorem v8589672447 : checked 32 8589672447 = true := join 32 8589672447 (by decide +kernel) v17179344894 v17179344895
theorem v4294836223 : checked 31 4294836223 = true := join 31 4294836223 (by decide +kernel) v8589672446 v8589672447
theorem v2147418111 : checked 30 2147418111 = true := join 30 2147418111 (by decide +kernel) v4294836222 v4294836223
theorem v1073709055 : checked 29 1073709055 = true := join 29 1073709055 (by decide +kernel) v2147418110 v2147418111
theorem v536854527 : checked 28 536854527 = true := join 28 536854527 (by decide +kernel) v1073709054 v1073709055
theorem v268427263 : checked 27 268427263 = true := join 27 268427263 (by decide +kernel) v536854526 v536854527
theorem v134213631 : checked 26 134213631 = true := join 26 134213631 (by decide +kernel) v268427262 v268427263
theorem v67106815 : checked 25 67106815 = true := join 25 67106815 (by decide +kernel) v134213630 v134213631
theorem v33553407 : checked 24 33553407 = true := join 24 33553407 (by decide +kernel) v67106814 v67106815
theorem v16776703 : checked 23 16776703 = true := join 23 16776703 (by decide +kernel) v33553406 v33553407
theorem v8388351 : checked 22 8388351 = true := join 22 8388351 (by decide +kernel) v16776702 v16776703
theorem v4194175 : checked 21 4194175 = true := join 21 4194175 (by decide +kernel) v8388350 v8388351
theorem v2097087 : checked 20 2097087 = true := join 20 2097087 (by decide +kernel) v4194174 v4194175
theorem v1048543 : checked 19 1048543 = true := join 19 1048543 (by decide +kernel) v2097086 v2097087
theorem v524271 : checked 18 524271 = true := join 18 524271 (by decide +kernel) v1048542 v1048543
theorem v262135 : checked 17 262135 = true := join 17 262135 (by decide +kernel) v524270 v524271
theorem v131067 : checked 16 131067 = true := join 16 131067 (by decide +kernel) v262134 v262135
theorem v65533 : checked 15 65533 = true := join 15 65533 (by decide +kernel) v131066 v131067
theorem v32766 : checked 14 32766 = true := join 14 32766 (by decide +kernel) v65532 v65533

end Erdos789.Middle
