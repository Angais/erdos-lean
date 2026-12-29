import ErdosNotes.P789.Input

set_option maxRecDepth 8192
set_option maxHeartbeats 0
namespace Erdos789

theorem v1516 : checked 10 1516 = true := by decide +kernel
theorem v3034 : checked 11 3034 = true := by decide +kernel
theorem v6070 : checked 12 6070 = true := by decide +kernel
theorem v12142 : checked 13 12142 = true := by decide +kernel
theorem v24286 : checked 14 24286 = true := by decide +kernel
theorem v48574 : checked 15 48574 = true := by decide +kernel
theorem v97150 : checked 16 97150 = true := by decide +kernel
theorem v194302 : checked 17 194302 = true := by decide +kernel
theorem v388606 : checked 18 388606 = true := by decide +kernel
theorem v777214 : checked 19 777214 = true := by decide +kernel
theorem v1554430 : checked 20 1554430 = true := by decide +kernel
theorem v3108862 : checked 21 3108862 = true := by decide +kernel
theorem v6217726 : checked 22 6217726 = true := by decide +kernel
theorem v12435454 : checked 23 12435454 = true := by decide +kernel
theorem v24870910 : checked 24 24870910 = true := by decide +kernel
theorem v49741822 : checked 25 49741822 = true := by decide +kernel
theorem v99483646 : checked 26 99483646 = true := by decide +kernel
theorem v99483647 : checked 26 99483647 = true := by decide +kernel
theorem v49741823 : checked 25 49741823 = true := join 25 49741823 (by decide +kernel) v99483646 v99483647
theorem v24870911 : checked 24 24870911 = true := join 24 24870911 (by decide +kernel) v49741822 v49741823
theorem v12435455 : checked 23 12435455 = true := join 23 12435455 (by decide +kernel) v24870910 v24870911
theorem v6217727 : checked 22 6217727 = true := join 22 6217727 (by decide +kernel) v12435454 v12435455
theorem v3108863 : checked 21 3108863 = true := join 21 3108863 (by decide +kernel) v6217726 v6217727
theorem v1554431 : checked 20 1554431 = true := join 20 1554431 (by decide +kernel) v3108862 v3108863
theorem v777215 : checked 19 777215 = true := join 19 777215 (by decide +kernel) v1554430 v1554431
theorem v388607 : checked 18 388607 = true := join 18 388607 (by decide +kernel) v777214 v777215
theorem v194303 : checked 17 194303 = true := join 17 194303 (by decide +kernel) v388606 v388607
theorem v97151 : checked 16 97151 = true := join 16 97151 (by decide +kernel) v194302 v194303
theorem v48575 : checked 15 48575 = true := join 15 48575 (by decide +kernel) v97150 v97151
theorem v24287 : checked 14 24287 = true := join 14 24287 (by decide +kernel) v48574 v48575
theorem v12143 : checked 13 12143 = true := join 13 12143 (by decide +kernel) v24286 v24287
theorem v6071 : checked 12 6071 = true := join 12 6071 (by decide +kernel) v12142 v12143
theorem v3035 : checked 11 3035 = true := join 11 3035 (by decide +kernel) v6070 v6071
theorem v1517 : checked 10 1517 = true := join 10 1517 (by decide +kernel) v3034 v3035
theorem v758 : checked 9 758 = true := join 9 758 (by decide +kernel) v1516 v1517
theorem v3036 : checked 11 3036 = true := by decide +kernel
theorem v6074 : checked 12 6074 = true := by decide +kernel
theorem v12150 : checked 13 12150 = true := by decide +kernel
theorem v24302 : checked 14 24302 = true := by decide +kernel
theorem v48606 : checked 15 48606 = true := by decide +kernel
theorem v97214 : checked 16 97214 = true := by decide +kernel
theorem v194430 : checked 17 194430 = true := by decide +kernel
theorem v388862 : checked 18 388862 = true := by decide +kernel
theorem v777726 : checked 19 777726 = true := by decide +kernel
theorem v1555454 : checked 20 1555454 = true := by decide +kernel
theorem v3110910 : checked 21 3110910 = true := by decide +kernel
theorem v6221822 : checked 22 6221822 = true := by decide +kernel
theorem v12443646 : checked 23 12443646 = true := by decide +kernel
theorem v24887294 : checked 24 24887294 = true := by decide +kernel
theorem v49774590 : checked 25 49774590 = true := by decide +kernel
theorem v99549182 : checked 26 99549182 = true := by decide +kernel
theorem v199098366 : checked 27 199098366 = true := by decide +kernel
theorem v398196734 : checked 28 398196734 = true := by decide +kernel
theorem v796393470 : checked 29 796393470 = true := by decide +kernel
theorem v1592786942 : checked 30 1592786942 = true := by decide +kernel
theorem v1592786943 : checked 30 1592786943 = true := by decide +kernel
theorem v796393471 : checked 29 796393471 = true := join 29 796393471 (by decide +kernel) v1592786942 v1592786943
theorem v398196735 : checked 28 398196735 = true := join 28 398196735 (by decide +kernel) v796393470 v796393471
theorem v199098367 : checked 27 199098367 = true := join 27 199098367 (by decide +kernel) v398196734 v398196735
theorem v99549183 : checked 26 99549183 = true := join 26 99549183 (by decide +kernel) v199098366 v199098367
theorem v49774591 : checked 25 49774591 = true := join 25 49774591 (by decide +kernel) v99549182 v99549183
theorem v24887295 : checked 24 24887295 = true := join 24 24887295 (by decide +kernel) v49774590 v49774591
theorem v12443647 : checked 23 12443647 = true := join 23 12443647 (by decide +kernel) v24887294 v24887295
theorem v6221823 : checked 22 6221823 = true := join 22 6221823 (by decide +kernel) v12443646 v12443647
theorem v3110911 : checked 21 3110911 = true := join 21 3110911 (by decide +kernel) v6221822 v6221823
theorem v1555455 : checked 20 1555455 = true := join 20 1555455 (by decide +kernel) v3110910 v3110911
theorem v777727 : checked 19 777727 = true := join 19 777727 (by decide +kernel) v1555454 v1555455
theorem v388863 : checked 18 388863 = true := join 18 388863 (by decide +kernel) v777726 v777727
theorem v194431 : checked 17 194431 = true := join 17 194431 (by decide +kernel) v388862 v388863
theorem v97215 : checked 16 97215 = true := join 16 97215 (by decide +kernel) v194430 v194431
theorem v48607 : checked 15 48607 = true := join 15 48607 (by decide +kernel) v97214 v97215
theorem v24303 : checked 14 24303 = true := join 14 24303 (by decide +kernel) v48606 v48607
theorem v12151 : checked 13 12151 = true := join 13 12151 (by decide +kernel) v24302 v24303
theorem v6075 : checked 12 6075 = true := join 12 6075 (by decide +kernel) v12150 v12151
theorem v3037 : checked 11 3037 = true := join 11 3037 (by decide +kernel) v6074 v6075
theorem v1518 : checked 10 1518 = true := join 10 1518 (by decide +kernel) v3036 v3037
theorem v6076 : checked 12 6076 = true := by decide +kernel
theorem v12154 : checked 13 12154 = true := by decide +kernel
theorem v24310 : checked 14 24310 = true := by decide +kernel
theorem v48622 : checked 15 48622 = true := by decide +kernel
theorem v97246 : checked 16 97246 = true := by decide +kernel
theorem v194494 : checked 17 194494 = true := by decide +kernel
theorem v388990 : checked 18 388990 = true := by decide +kernel
theorem v777982 : checked 19 777982 = true := by decide +kernel
theorem v1555966 : checked 20 1555966 = true := by decide +kernel
theorem v3111934 : checked 21 3111934 = true := by decide +kernel
theorem v6223870 : checked 22 6223870 = true := by decide +kernel
theorem v12447742 : checked 23 12447742 = true := by decide +kernel
theorem v24895486 : checked 24 24895486 = true := by decide +kernel
theorem v49790974 : checked 25 49790974 = true := by decide +kernel
theorem v99581950 : checked 26 99581950 = true := by decide +kernel
theorem v199163902 : checked 27 199163902 = true := by decide +kernel
theorem v199163903 : checked 27 199163903 = true := by decide +kernel
theorem v99581951 : checked 26 99581951 = true := join 26 99581951 (by decide +kernel) v199163902 v199163903
theorem v49790975 : checked 25 49790975 = true := join 25 49790975 (by decide +kernel) v99581950 v99581951
theorem v24895487 : checked 24 24895487 = true := join 24 24895487 (by decide +kernel) v49790974 v49790975
theorem v12447743 : checked 23 12447743 = true := join 23 12447743 (by decide +kernel) v24895486 v24895487
theorem v6223871 : checked 22 6223871 = true := join 22 6223871 (by decide +kernel) v12447742 v12447743
theorem v3111935 : checked 21 3111935 = true := join 21 3111935 (by decide +kernel) v6223870 v6223871
theorem v1555967 : checked 20 1555967 = true := join 20 1555967 (by decide +kernel) v3111934 v3111935
theorem v777983 : checked 19 777983 = true := join 19 777983 (by decide +kernel) v1555966 v1555967
theorem v388991 : checked 18 388991 = true := join 18 388991 (by decide +kernel) v777982 v777983
theorem v194495 : checked 17 194495 = true := join 17 194495 (by decide +kernel) v388990 v388991
theorem v97247 : checked 16 97247 = true := join 16 97247 (by decide +kernel) v194494 v194495
theorem v48623 : checked 15 48623 = true := join 15 48623 (by decide +kernel) v97246 v97247
theorem v24311 : checked 14 24311 = true := join 14 24311 (by decide +kernel) v48622 v48623
theorem v12155 : checked 13 12155 = true := join 13 12155 (by decide +kernel) v24310 v24311
theorem v6077 : checked 12 6077 = true := join 12 6077 (by decide +kernel) v12154 v12155
theorem v3038 : checked 11 3038 = true := join 11 3038 (by decide +kernel) v6076 v6077
theorem v12156 : checked 13 12156 = true := by decide +kernel
theorem v24314 : checked 14 24314 = true := by decide +kernel
theorem v48630 : checked 15 48630 = true := by decide +kernel
theorem v97262 : checked 16 97262 = true := by decide +kernel
theorem v194526 : checked 17 194526 = true := by decide +kernel
theorem v389054 : checked 18 389054 = true := by decide +kernel
theorem v778110 : checked 19 778110 = true := by decide +kernel
theorem v1556222 : checked 20 1556222 = true := by decide +kernel
theorem v3112446 : checked 21 3112446 = true := by decide +kernel
theorem v6224894 : checked 22 6224894 = true := by decide +kernel
theorem v12449790 : checked 23 12449790 = true := by decide +kernel
theorem v24899582 : checked 24 24899582 = true := by decide +kernel
theorem v49799166 : checked 25 49799166 = true := by decide +kernel
theorem v99598334 : checked 26 99598334 = true := by decide +kernel
theorem v199196670 : checked 27 199196670 = true := by decide +kernel
theorem v199196671 : checked 27 199196671 = true := by decide +kernel
theorem v99598335 : checked 26 99598335 = true := join 26 99598335 (by decide +kernel) v199196670 v199196671
theorem v49799167 : checked 25 49799167 = true := join 25 49799167 (by decide +kernel) v99598334 v99598335
theorem v24899583 : checked 24 24899583 = true := join 24 24899583 (by decide +kernel) v49799166 v49799167
theorem v12449791 : checked 23 12449791 = true := join 23 12449791 (by decide +kernel) v24899582 v24899583
theorem v6224895 : checked 22 6224895 = true := join 22 6224895 (by decide +kernel) v12449790 v12449791
theorem v3112447 : checked 21 3112447 = true := join 21 3112447 (by decide +kernel) v6224894 v6224895
theorem v1556223 : checked 20 1556223 = true := join 20 1556223 (by decide +kernel) v3112446 v3112447
theorem v778111 : checked 19 778111 = true := join 19 778111 (by decide +kernel) v1556222 v1556223
theorem v389055 : checked 18 389055 = true := join 18 389055 (by decide +kernel) v778110 v778111
theorem v194527 : checked 17 194527 = true := join 17 194527 (by decide +kernel) v389054 v389055
theorem v97263 : checked 16 97263 = true := join 16 97263 (by decide +kernel) v194526 v194527
theorem v48631 : checked 15 48631 = true := join 15 48631 (by decide +kernel) v97262 v97263
theorem v24315 : checked 14 24315 = true := join 14 24315 (by decide +kernel) v48630 v48631
theorem v12157 : checked 13 12157 = true := join 13 12157 (by decide +kernel) v24314 v24315
theorem v6078 : checked 12 6078 = true := join 12 6078 (by decide +kernel) v12156 v12157

end Erdos789
