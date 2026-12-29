import ErdosNotes.P789.Middle.Core

set_option maxRecDepth 8192
set_option maxHeartbeats 0
namespace Erdos789.Middle

theorem v380 : checked 8 380 = true := by decide +kernel
theorem v762 : checked 9 762 = true := by decide +kernel
theorem v1526 : checked 10 1526 = true := by decide +kernel
theorem v3054 : checked 11 3054 = true := by decide +kernel
theorem v6110 : checked 12 6110 = true := by decide +kernel
theorem v12222 : checked 13 12222 = true := by decide +kernel
theorem v24446 : checked 14 24446 = true := by decide +kernel
theorem v48894 : checked 15 48894 = true := by decide +kernel
theorem v97790 : checked 16 97790 = true := by decide +kernel
theorem v195582 : checked 17 195582 = true := by decide +kernel
theorem v391166 : checked 18 391166 = true := by decide +kernel
theorem v782334 : checked 19 782334 = true := by decide +kernel
theorem v1564670 : checked 20 1564670 = true := by decide +kernel
theorem v3129342 : checked 21 3129342 = true := by decide +kernel
theorem v6258686 : checked 22 6258686 = true := by decide +kernel
theorem v12517374 : checked 23 12517374 = true := by decide +kernel
theorem v12517375 : checked 23 12517375 = true := by decide +kernel
theorem v6258687 : checked 22 6258687 = true := join 22 6258687 (by decide +kernel) v12517374 v12517375
theorem v3129343 : checked 21 3129343 = true := join 21 3129343 (by decide +kernel) v6258686 v6258687
theorem v1564671 : checked 20 1564671 = true := join 20 1564671 (by decide +kernel) v3129342 v3129343
theorem v782335 : checked 19 782335 = true := join 19 782335 (by decide +kernel) v1564670 v1564671
theorem v391167 : checked 18 391167 = true := join 18 391167 (by decide +kernel) v782334 v782335
theorem v195583 : checked 17 195583 = true := join 17 195583 (by decide +kernel) v391166 v391167
theorem v97791 : checked 16 97791 = true := join 16 97791 (by decide +kernel) v195582 v195583
theorem v48895 : checked 15 48895 = true := join 15 48895 (by decide +kernel) v97790 v97791
theorem v24447 : checked 14 24447 = true := join 14 24447 (by decide +kernel) v48894 v48895
theorem v12223 : checked 13 12223 = true := join 13 12223 (by decide +kernel) v24446 v24447
theorem v6111 : checked 12 6111 = true := join 12 6111 (by decide +kernel) v12222 v12223
theorem v3055 : checked 11 3055 = true := join 11 3055 (by decide +kernel) v6110 v6111
theorem v1527 : checked 10 1527 = true := join 10 1527 (by decide +kernel) v3054 v3055
theorem v763 : checked 9 763 = true := join 9 763 (by decide +kernel) v1526 v1527
theorem v381 : checked 8 381 = true := join 8 381 (by decide +kernel) v762 v763
theorem v190 : checked 7 190 = true := join 7 190 (by decide +kernel) v380 v381
theorem v764 : checked 9 764 = true := by decide +kernel
theorem v1530 : checked 10 1530 = true := by decide +kernel
theorem v3062 : checked 11 3062 = true := by decide +kernel
theorem v6126 : checked 12 6126 = true := by decide +kernel
theorem v12254 : checked 13 12254 = true := by decide +kernel
theorem v24510 : checked 14 24510 = true := by decide +kernel
theorem v49022 : checked 15 49022 = true := by decide +kernel
theorem v98046 : checked 16 98046 = true := by decide +kernel
theorem v196094 : checked 17 196094 = true := by decide +kernel
theorem v392190 : checked 18 392190 = true := by decide +kernel
theorem v784382 : checked 19 784382 = true := by decide +kernel
theorem v1568766 : checked 20 1568766 = true := by decide +kernel
theorem v3137534 : checked 21 3137534 = true := by decide +kernel
theorem v6275070 : checked 22 6275070 = true := by decide +kernel
theorem v12550142 : checked 23 12550142 = true := by decide +kernel
theorem v12550143 : checked 23 12550143 = true := by decide +kernel
theorem v6275071 : checked 22 6275071 = true := join 22 6275071 (by decide +kernel) v12550142 v12550143
theorem v3137535 : checked 21 3137535 = true := join 21 3137535 (by decide +kernel) v6275070 v6275071
theorem v1568767 : checked 20 1568767 = true := join 20 1568767 (by decide +kernel) v3137534 v3137535
theorem v784383 : checked 19 784383 = true := join 19 784383 (by decide +kernel) v1568766 v1568767
theorem v392191 : checked 18 392191 = true := join 18 392191 (by decide +kernel) v784382 v784383
theorem v196095 : checked 17 196095 = true := join 17 196095 (by decide +kernel) v392190 v392191
theorem v98047 : checked 16 98047 = true := join 16 98047 (by decide +kernel) v196094 v196095
theorem v49023 : checked 15 49023 = true := join 15 49023 (by decide +kernel) v98046 v98047
theorem v24511 : checked 14 24511 = true := join 14 24511 (by decide +kernel) v49022 v49023
theorem v12255 : checked 13 12255 = true := join 13 12255 (by decide +kernel) v24510 v24511
theorem v6127 : checked 12 6127 = true := join 12 6127 (by decide +kernel) v12254 v12255
theorem v3063 : checked 11 3063 = true := join 11 3063 (by decide +kernel) v6126 v6127
theorem v1531 : checked 10 1531 = true := join 10 1531 (by decide +kernel) v3062 v3063
theorem v765 : checked 9 765 = true := join 9 765 (by decide +kernel) v1530 v1531
theorem v382 : checked 8 382 = true := join 8 382 (by decide +kernel) v764 v765
theorem v1532 : checked 10 1532 = true := by decide +kernel
theorem v3066 : checked 11 3066 = true := by decide +kernel
theorem v6134 : checked 12 6134 = true := by decide +kernel
theorem v12270 : checked 13 12270 = true := by decide +kernel
theorem v24542 : checked 14 24542 = true := by decide +kernel
theorem v49086 : checked 15 49086 = true := by decide +kernel
theorem v98174 : checked 16 98174 = true := by decide +kernel
theorem v196350 : checked 17 196350 = true := by decide +kernel
theorem v392702 : checked 18 392702 = true := by decide +kernel
theorem v785406 : checked 19 785406 = true := by decide +kernel
theorem v1570814 : checked 20 1570814 = true := by decide +kernel
theorem v3141630 : checked 21 3141630 = true := by decide +kernel
theorem v6283262 : checked 22 6283262 = true := by decide +kernel
theorem v12566526 : checked 23 12566526 = true := by decide +kernel
theorem v25133054 : checked 24 25133054 = true := by decide +kernel
theorem v25133055 : checked 24 25133055 = true := by decide +kernel
theorem v12566527 : checked 23 12566527 = true := join 23 12566527 (by decide +kernel) v25133054 v25133055
theorem v6283263 : checked 22 6283263 = true := join 22 6283263 (by decide +kernel) v12566526 v12566527
theorem v3141631 : checked 21 3141631 = true := join 21 3141631 (by decide +kernel) v6283262 v6283263
theorem v1570815 : checked 20 1570815 = true := join 20 1570815 (by decide +kernel) v3141630 v3141631
theorem v785407 : checked 19 785407 = true := join 19 785407 (by decide +kernel) v1570814 v1570815
theorem v392703 : checked 18 392703 = true := join 18 392703 (by decide +kernel) v785406 v785407
theorem v196351 : checked 17 196351 = true := join 17 196351 (by decide +kernel) v392702 v392703
theorem v98175 : checked 16 98175 = true := join 16 98175 (by decide +kernel) v196350 v196351
theorem v49087 : checked 15 49087 = true := join 15 49087 (by decide +kernel) v98174 v98175
theorem v24543 : checked 14 24543 = true := join 14 24543 (by decide +kernel) v49086 v49087
theorem v12271 : checked 13 12271 = true := join 13 12271 (by decide +kernel) v24542 v24543
theorem v6135 : checked 12 6135 = true := join 12 6135 (by decide +kernel) v12270 v12271
theorem v3067 : checked 11 3067 = true := join 11 3067 (by decide +kernel) v6134 v6135
theorem v1533 : checked 10 1533 = true := join 10 1533 (by decide +kernel) v3066 v3067
theorem v766 : checked 9 766 = true := join 9 766 (by decide +kernel) v1532 v1533

end Erdos789.Middle
