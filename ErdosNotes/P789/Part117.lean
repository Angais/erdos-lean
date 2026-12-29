import ErdosNotes.P789.Input

set_option maxRecDepth 8192
set_option maxHeartbeats 0
namespace Erdos789

theorem v67043324 : checked 25 67043324 = true := by decide +kernel
theorem v134086650 : checked 26 134086650 = true := by decide +kernel
theorem v268173302 : checked 27 268173302 = true := by decide +kernel
theorem v536346606 : checked 28 536346606 = true := by decide +kernel
theorem v1072693214 : checked 29 1072693214 = true := by decide +kernel
theorem v2145386430 : checked 30 2145386430 = true := by decide +kernel
theorem v4290772862 : checked 31 4290772862 = true := by decide +kernel
theorem v8581545726 : checked 32 8581545726 = true := by decide +kernel
theorem v17163091454 : checked 33 17163091454 = true := by decide +kernel
theorem v34326182910 : checked 34 34326182910 = true := by decide +kernel
theorem v68652365822 : checked 35 68652365822 = true := by decide +kernel
theorem v137304731646 : checked 36 137304731646 = true := by decide +kernel
theorem v274609463294 : checked 37 274609463294 = true := by decide +kernel
theorem v549218926590 : checked 38 549218926590 = true := by decide +kernel
theorem v1098437853182 : checked 39 1098437853182 = true := by decide +kernel
theorem v2196875706366 : checked 40 2196875706366 = true := by decide +kernel
theorem v2196875706367 : checked 40 2196875706367 = true := by decide +kernel
theorem v1098437853183 : checked 39 1098437853183 = true := join 39 1098437853183 (by decide +kernel) v2196875706366 v2196875706367
theorem v549218926591 : checked 38 549218926591 = true := join 38 549218926591 (by decide +kernel) v1098437853182 v1098437853183
theorem v274609463295 : checked 37 274609463295 = true := join 37 274609463295 (by decide +kernel) v549218926590 v549218926591
theorem v137304731647 : checked 36 137304731647 = true := join 36 137304731647 (by decide +kernel) v274609463294 v274609463295
theorem v68652365823 : checked 35 68652365823 = true := join 35 68652365823 (by decide +kernel) v137304731646 v137304731647
theorem v34326182911 : checked 34 34326182911 = true := join 34 34326182911 (by decide +kernel) v68652365822 v68652365823
theorem v17163091455 : checked 33 17163091455 = true := join 33 17163091455 (by decide +kernel) v34326182910 v34326182911
theorem v8581545727 : checked 32 8581545727 = true := join 32 8581545727 (by decide +kernel) v17163091454 v17163091455
theorem v4290772863 : checked 31 4290772863 = true := join 31 4290772863 (by decide +kernel) v8581545726 v8581545727
theorem v2145386431 : checked 30 2145386431 = true := join 30 2145386431 (by decide +kernel) v4290772862 v4290772863
theorem v1072693215 : checked 29 1072693215 = true := join 29 1072693215 (by decide +kernel) v2145386430 v2145386431
theorem v536346607 : checked 28 536346607 = true := join 28 536346607 (by decide +kernel) v1072693214 v1072693215
theorem v268173303 : checked 27 268173303 = true := join 27 268173303 (by decide +kernel) v536346606 v536346607
theorem v134086651 : checked 26 134086651 = true := join 26 134086651 (by decide +kernel) v268173302 v268173303
theorem v67043325 : checked 25 67043325 = true := join 25 67043325 (by decide +kernel) v134086650 v134086651
theorem v33521662 : checked 24 33521662 = true := join 24 33521662 (by decide +kernel) v67043324 v67043325
theorem v134086652 : checked 26 134086652 = true := by decide +kernel
theorem v268173306 : checked 27 268173306 = true := by decide +kernel
theorem v536346614 : checked 28 536346614 = true := by decide +kernel
theorem v1072693230 : checked 29 1072693230 = true := by decide +kernel
theorem v2145386462 : checked 30 2145386462 = true := by decide +kernel
theorem v4290772926 : checked 31 4290772926 = true := by decide +kernel
theorem v8581545854 : checked 32 8581545854 = true := by decide +kernel
theorem v17163091710 : checked 33 17163091710 = true := by decide +kernel
theorem v34326183422 : checked 34 34326183422 = true := by decide +kernel
theorem v68652366846 : checked 35 68652366846 = true := by decide +kernel
theorem v137304733694 : checked 36 137304733694 = true := by decide +kernel
theorem v274609467390 : checked 37 274609467390 = true := by decide +kernel
theorem v549218934782 : checked 38 549218934782 = true := by decide +kernel
theorem v1098437869566 : checked 39 1098437869566 = true := by decide +kernel
theorem v2196875739134 : checked 40 2196875739134 = true := by decide +kernel
theorem v4393751478270 : checked 41 4393751478270 = true := by decide +kernel
theorem v8787502956542 : checked 42 8787502956542 = true := by decide +kernel
theorem v8787502956543 : checked 42 8787502956543 = true := by decide +kernel
theorem v4393751478271 : checked 41 4393751478271 = true := join 41 4393751478271 (by decide +kernel) v8787502956542 v8787502956543
theorem v2196875739135 : checked 40 2196875739135 = true := join 40 2196875739135 (by decide +kernel) v4393751478270 v4393751478271
theorem v1098437869567 : checked 39 1098437869567 = true := join 39 1098437869567 (by decide +kernel) v2196875739134 v2196875739135
theorem v549218934783 : checked 38 549218934783 = true := join 38 549218934783 (by decide +kernel) v1098437869566 v1098437869567
theorem v274609467391 : checked 37 274609467391 = true := join 37 274609467391 (by decide +kernel) v549218934782 v549218934783
theorem v137304733695 : checked 36 137304733695 = true := join 36 137304733695 (by decide +kernel) v274609467390 v274609467391
theorem v68652366847 : checked 35 68652366847 = true := join 35 68652366847 (by decide +kernel) v137304733694 v137304733695
theorem v34326183423 : checked 34 34326183423 = true := join 34 34326183423 (by decide +kernel) v68652366846 v68652366847
theorem v17163091711 : checked 33 17163091711 = true := join 33 17163091711 (by decide +kernel) v34326183422 v34326183423
theorem v8581545855 : checked 32 8581545855 = true := join 32 8581545855 (by decide +kernel) v17163091710 v17163091711
theorem v4290772927 : checked 31 4290772927 = true := join 31 4290772927 (by decide +kernel) v8581545854 v8581545855
theorem v2145386463 : checked 30 2145386463 = true := join 30 2145386463 (by decide +kernel) v4290772926 v4290772927
theorem v1072693231 : checked 29 1072693231 = true := join 29 1072693231 (by decide +kernel) v2145386462 v2145386463
theorem v536346615 : checked 28 536346615 = true := join 28 536346615 (by decide +kernel) v1072693230 v1072693231
theorem v268173307 : checked 27 268173307 = true := join 27 268173307 (by decide +kernel) v536346614 v536346615
theorem v134086653 : checked 26 134086653 = true := join 26 134086653 (by decide +kernel) v268173306 v268173307
theorem v67043326 : checked 25 67043326 = true := join 25 67043326 (by decide +kernel) v134086652 v134086653
theorem v268173308 : checked 27 268173308 = true := by decide +kernel
theorem v536346618 : checked 28 536346618 = true := by decide +kernel
theorem v1072693238 : checked 29 1072693238 = true := by decide +kernel
theorem v2145386478 : checked 30 2145386478 = true := by decide +kernel
theorem v4290772958 : checked 31 4290772958 = true := by decide +kernel
theorem v8581545918 : checked 32 8581545918 = true := by decide +kernel
theorem v17163091838 : checked 33 17163091838 = true := by decide +kernel
theorem v34326183678 : checked 34 34326183678 = true := by decide +kernel
theorem v68652367358 : checked 35 68652367358 = true := by decide +kernel
theorem v137304734718 : checked 36 137304734718 = true := by decide +kernel
theorem v274609469438 : checked 37 274609469438 = true := by decide +kernel
theorem v549218938878 : checked 38 549218938878 = true := by decide +kernel
theorem v1098437877758 : checked 39 1098437877758 = true := by decide +kernel
theorem v1098437877759 : checked 39 1098437877759 = true := by decide +kernel
theorem v549218938879 : checked 38 549218938879 = true := join 38 549218938879 (by decide +kernel) v1098437877758 v1098437877759
theorem v274609469439 : checked 37 274609469439 = true := join 37 274609469439 (by decide +kernel) v549218938878 v549218938879
theorem v137304734719 : checked 36 137304734719 = true := join 36 137304734719 (by decide +kernel) v274609469438 v274609469439
theorem v68652367359 : checked 35 68652367359 = true := join 35 68652367359 (by decide +kernel) v137304734718 v137304734719
theorem v34326183679 : checked 34 34326183679 = true := join 34 34326183679 (by decide +kernel) v68652367358 v68652367359
theorem v17163091839 : checked 33 17163091839 = true := join 33 17163091839 (by decide +kernel) v34326183678 v34326183679
theorem v8581545919 : checked 32 8581545919 = true := join 32 8581545919 (by decide +kernel) v17163091838 v17163091839
theorem v4290772959 : checked 31 4290772959 = true := join 31 4290772959 (by decide +kernel) v8581545918 v8581545919
theorem v2145386479 : checked 30 2145386479 = true := join 30 2145386479 (by decide +kernel) v4290772958 v4290772959
theorem v1072693239 : checked 29 1072693239 = true := join 29 1072693239 (by decide +kernel) v2145386478 v2145386479
theorem v536346619 : checked 28 536346619 = true := join 28 536346619 (by decide +kernel) v1072693238 v1072693239
theorem v268173309 : checked 27 268173309 = true := join 27 268173309 (by decide +kernel) v536346618 v536346619
theorem v134086654 : checked 26 134086654 = true := join 26 134086654 (by decide +kernel) v268173308 v268173309
theorem v536346620 : checked 28 536346620 = true := by decide +kernel
theorem v1072693242 : checked 29 1072693242 = true := by decide +kernel
theorem v2145386486 : checked 30 2145386486 = true := by decide +kernel
theorem v4290772974 : checked 31 4290772974 = true := by decide +kernel
theorem v8581545950 : checked 32 8581545950 = true := by decide +kernel
theorem v17163091902 : checked 33 17163091902 = true := by decide +kernel
theorem v34326183806 : checked 34 34326183806 = true := by decide +kernel
theorem v68652367614 : checked 35 68652367614 = true := by decide +kernel
theorem v137304735230 : checked 36 137304735230 = true := by decide +kernel
theorem v274609470462 : checked 37 274609470462 = true := by decide +kernel
theorem v549218940926 : checked 38 549218940926 = true := by decide +kernel
theorem v1098437881854 : checked 39 1098437881854 = true := by decide +kernel
theorem v2196875763710 : checked 40 2196875763710 = true := by decide +kernel
theorem v4393751527422 : checked 41 4393751527422 = true := by decide +kernel
theorem v8787503054846 : checked 42 8787503054846 = true := by decide +kernel
theorem v8787503054847 : checked 42 8787503054847 = true := by decide +kernel
theorem v4393751527423 : checked 41 4393751527423 = true := join 41 4393751527423 (by decide +kernel) v8787503054846 v8787503054847
theorem v2196875763711 : checked 40 2196875763711 = true := join 40 2196875763711 (by decide +kernel) v4393751527422 v4393751527423
theorem v1098437881855 : checked 39 1098437881855 = true := join 39 1098437881855 (by decide +kernel) v2196875763710 v2196875763711
theorem v549218940927 : checked 38 549218940927 = true := join 38 549218940927 (by decide +kernel) v1098437881854 v1098437881855
theorem v274609470463 : checked 37 274609470463 = true := join 37 274609470463 (by decide +kernel) v549218940926 v549218940927
theorem v137304735231 : checked 36 137304735231 = true := join 36 137304735231 (by decide +kernel) v274609470462 v274609470463
theorem v68652367615 : checked 35 68652367615 = true := join 35 68652367615 (by decide +kernel) v137304735230 v137304735231
theorem v34326183807 : checked 34 34326183807 = true := join 34 34326183807 (by decide +kernel) v68652367614 v68652367615
theorem v17163091903 : checked 33 17163091903 = true := join 33 17163091903 (by decide +kernel) v34326183806 v34326183807
theorem v8581545951 : checked 32 8581545951 = true := join 32 8581545951 (by decide +kernel) v17163091902 v17163091903
theorem v4290772975 : checked 31 4290772975 = true := join 31 4290772975 (by decide +kernel) v8581545950 v8581545951
theorem v2145386487 : checked 30 2145386487 = true := join 30 2145386487 (by decide +kernel) v4290772974 v4290772975
theorem v1072693243 : checked 29 1072693243 = true := join 29 1072693243 (by decide +kernel) v2145386486 v2145386487
theorem v536346621 : checked 28 536346621 = true := join 28 536346621 (by decide +kernel) v1072693242 v1072693243
theorem v268173310 : checked 27 268173310 = true := join 27 268173310 (by decide +kernel) v536346620 v536346621
theorem v1072693244 : checked 29 1072693244 = true := by decide +kernel
theorem v2145386490 : checked 30 2145386490 = true := by decide +kernel
theorem v4290772982 : checked 31 4290772982 = true := by decide +kernel
theorem v8581545966 : checked 32 8581545966 = true := by decide +kernel
theorem v17163091934 : checked 33 17163091934 = true := by decide +kernel
theorem v34326183870 : checked 34 34326183870 = true := by decide +kernel
theorem v68652367742 : checked 35 68652367742 = true := by decide +kernel
theorem v137304735486 : checked 36 137304735486 = true := by decide +kernel
theorem v274609470974 : checked 37 274609470974 = true := by decide +kernel
theorem v549218941950 : checked 38 549218941950 = true := by decide +kernel
theorem v1098437883902 : checked 39 1098437883902 = true := by decide +kernel
theorem v2196875767806 : checked 40 2196875767806 = true := by decide +kernel
theorem v2196875767807 : checked 40 2196875767807 = true := by decide +kernel
theorem v1098437883903 : checked 39 1098437883903 = true := join 39 1098437883903 (by decide +kernel) v2196875767806 v2196875767807
theorem v549218941951 : checked 38 549218941951 = true := join 38 549218941951 (by decide +kernel) v1098437883902 v1098437883903
theorem v274609470975 : checked 37 274609470975 = true := join 37 274609470975 (by decide +kernel) v549218941950 v549218941951
theorem v137304735487 : checked 36 137304735487 = true := join 36 137304735487 (by decide +kernel) v274609470974 v274609470975
theorem v68652367743 : checked 35 68652367743 = true := join 35 68652367743 (by decide +kernel) v137304735486 v137304735487
theorem v34326183871 : checked 34 34326183871 = true := join 34 34326183871 (by decide +kernel) v68652367742 v68652367743
theorem v17163091935 : checked 33 17163091935 = true := join 33 17163091935 (by decide +kernel) v34326183870 v34326183871
theorem v8581545967 : checked 32 8581545967 = true := join 32 8581545967 (by decide +kernel) v17163091934 v17163091935
theorem v4290772983 : checked 31 4290772983 = true := join 31 4290772983 (by decide +kernel) v8581545966 v8581545967
theorem v2145386491 : checked 30 2145386491 = true := join 30 2145386491 (by decide +kernel) v4290772982 v4290772983
theorem v1072693245 : checked 29 1072693245 = true := join 29 1072693245 (by decide +kernel) v2145386490 v2145386491
theorem v536346622 : checked 28 536346622 = true := join 28 536346622 (by decide +kernel) v1072693244 v1072693245

end Erdos789
