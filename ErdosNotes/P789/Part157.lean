import ErdosNotes.P789.Input

set_option maxRecDepth 8192
set_option maxHeartbeats 0
namespace Erdos789

theorem v2147483640 : checked 30 2147483640 = true := by decide +kernel
theorem v4294967282 : checked 31 4294967282 = true := by decide +kernel
theorem v8589934566 : checked 32 8589934566 = true := by decide +kernel
theorem v17179869134 : checked 33 17179869134 = true := by decide +kernel
theorem v34359738270 : checked 34 34359738270 = true := by decide +kernel
theorem v68719476542 : checked 35 68719476542 = true := by decide +kernel
theorem v137438953086 : checked 36 137438953086 = true := by decide +kernel
theorem v274877906174 : checked 37 274877906174 = true := by decide +kernel
theorem v549755812350 : checked 38 549755812350 = true := by decide +kernel
theorem v1099511624702 : checked 39 1099511624702 = true := by decide +kernel
theorem v2199023249406 : checked 40 2199023249406 = true := by decide +kernel
theorem v4398046498814 : checked 41 4398046498814 = true := by decide +kernel
theorem v4398046498815 : checked 41 4398046498815 = true := by decide +kernel
theorem v2199023249407 : checked 40 2199023249407 = true := join 40 2199023249407 (by decide +kernel) v4398046498814 v4398046498815
theorem v1099511624703 : checked 39 1099511624703 = true := join 39 1099511624703 (by decide +kernel) v2199023249406 v2199023249407
theorem v549755812351 : checked 38 549755812351 = true := join 38 549755812351 (by decide +kernel) v1099511624702 v1099511624703
theorem v274877906175 : checked 37 274877906175 = true := join 37 274877906175 (by decide +kernel) v549755812350 v549755812351
theorem v137438953087 : checked 36 137438953087 = true := join 36 137438953087 (by decide +kernel) v274877906174 v274877906175
theorem v68719476543 : checked 35 68719476543 = true := join 35 68719476543 (by decide +kernel) v137438953086 v137438953087
theorem v34359738271 : checked 34 34359738271 = true := join 34 34359738271 (by decide +kernel) v68719476542 v68719476543
theorem v17179869135 : checked 33 17179869135 = true := join 33 17179869135 (by decide +kernel) v34359738270 v34359738271
theorem v8589934567 : checked 32 8589934567 = true := join 32 8589934567 (by decide +kernel) v17179869134 v17179869135
theorem v4294967283 : checked 31 4294967283 = true := join 31 4294967283 (by decide +kernel) v8589934566 v8589934567
theorem v2147483641 : checked 30 2147483641 = true := join 30 2147483641 (by decide +kernel) v4294967282 v4294967283
theorem v1073741820 : checked 29 1073741820 = true := join 29 1073741820 (by decide +kernel) v2147483640 v2147483641
theorem v4294967284 : checked 31 4294967284 = true := by decide +kernel
theorem v8589934570 : checked 32 8589934570 = true := by decide +kernel
theorem v17179869142 : checked 33 17179869142 = true := by decide +kernel
theorem v34359738286 : checked 34 34359738286 = true := by decide +kernel
theorem v68719476574 : checked 35 68719476574 = true := by decide +kernel
theorem v137438953150 : checked 36 137438953150 = true := by decide +kernel
theorem v274877906302 : checked 37 274877906302 = true := by decide +kernel
theorem v549755812606 : checked 38 549755812606 = true := by decide +kernel
theorem v1099511625214 : checked 39 1099511625214 = true := by decide +kernel
theorem v1099511625215 : checked 39 1099511625215 = true := by decide +kernel
theorem v549755812607 : checked 38 549755812607 = true := join 38 549755812607 (by decide +kernel) v1099511625214 v1099511625215
theorem v274877906303 : checked 37 274877906303 = true := join 37 274877906303 (by decide +kernel) v549755812606 v549755812607
theorem v137438953151 : checked 36 137438953151 = true := join 36 137438953151 (by decide +kernel) v274877906302 v274877906303
theorem v68719476575 : checked 35 68719476575 = true := join 35 68719476575 (by decide +kernel) v137438953150 v137438953151
theorem v34359738287 : checked 34 34359738287 = true := join 34 34359738287 (by decide +kernel) v68719476574 v68719476575
theorem v17179869143 : checked 33 17179869143 = true := join 33 17179869143 (by decide +kernel) v34359738286 v34359738287
theorem v8589934571 : checked 32 8589934571 = true := join 32 8589934571 (by decide +kernel) v17179869142 v17179869143
theorem v4294967285 : checked 31 4294967285 = true := join 31 4294967285 (by decide +kernel) v8589934570 v8589934571
theorem v2147483642 : checked 30 2147483642 = true := join 30 2147483642 (by decide +kernel) v4294967284 v4294967285
theorem v8589934572 : checked 32 8589934572 = true := by decide +kernel
theorem v17179869146 : checked 33 17179869146 = true := by decide +kernel
theorem v34359738294 : checked 34 34359738294 = true := by decide +kernel
theorem v68719476590 : checked 35 68719476590 = true := by decide +kernel
theorem v137438953182 : checked 36 137438953182 = true := by decide +kernel
theorem v274877906366 : checked 37 274877906366 = true := by decide +kernel
theorem v549755812734 : checked 38 549755812734 = true := by decide +kernel
theorem v1099511625470 : checked 39 1099511625470 = true := by decide +kernel
theorem v2199023250942 : checked 40 2199023250942 = true := by decide +kernel
theorem v2199023250943 : checked 40 2199023250943 = true := by decide +kernel
theorem v1099511625471 : checked 39 1099511625471 = true := join 39 1099511625471 (by decide +kernel) v2199023250942 v2199023250943
theorem v549755812735 : checked 38 549755812735 = true := join 38 549755812735 (by decide +kernel) v1099511625470 v1099511625471
theorem v274877906367 : checked 37 274877906367 = true := join 37 274877906367 (by decide +kernel) v549755812734 v549755812735
theorem v137438953183 : checked 36 137438953183 = true := join 36 137438953183 (by decide +kernel) v274877906366 v274877906367
theorem v68719476591 : checked 35 68719476591 = true := join 35 68719476591 (by decide +kernel) v137438953182 v137438953183
theorem v34359738295 : checked 34 34359738295 = true := join 34 34359738295 (by decide +kernel) v68719476590 v68719476591
theorem v17179869147 : checked 33 17179869147 = true := join 33 17179869147 (by decide +kernel) v34359738294 v34359738295
theorem v8589934573 : checked 32 8589934573 = true := join 32 8589934573 (by decide +kernel) v17179869146 v17179869147
theorem v4294967286 : checked 31 4294967286 = true := join 31 4294967286 (by decide +kernel) v8589934572 v8589934573
theorem v17179869148 : checked 33 17179869148 = true := by decide +kernel
theorem v34359738298 : checked 34 34359738298 = true := by decide +kernel
theorem v68719476598 : checked 35 68719476598 = true := by decide +kernel
theorem v137438953198 : checked 36 137438953198 = true := by decide +kernel
theorem v274877906398 : checked 37 274877906398 = true := by decide +kernel
theorem v549755812798 : checked 38 549755812798 = true := by decide +kernel
theorem v1099511625598 : checked 39 1099511625598 = true := by decide +kernel
theorem v2199023251198 : checked 40 2199023251198 = true := by decide +kernel
theorem v2199023251199 : checked 40 2199023251199 = true := by decide +kernel
theorem v1099511625599 : checked 39 1099511625599 = true := join 39 1099511625599 (by decide +kernel) v2199023251198 v2199023251199
theorem v549755812799 : checked 38 549755812799 = true := join 38 549755812799 (by decide +kernel) v1099511625598 v1099511625599
theorem v274877906399 : checked 37 274877906399 = true := join 37 274877906399 (by decide +kernel) v549755812798 v549755812799
theorem v137438953199 : checked 36 137438953199 = true := join 36 137438953199 (by decide +kernel) v274877906398 v274877906399
theorem v68719476599 : checked 35 68719476599 = true := join 35 68719476599 (by decide +kernel) v137438953198 v137438953199
theorem v34359738299 : checked 34 34359738299 = true := join 34 34359738299 (by decide +kernel) v68719476598 v68719476599
theorem v17179869149 : checked 33 17179869149 = true := join 33 17179869149 (by decide +kernel) v34359738298 v34359738299
theorem v8589934574 : checked 32 8589934574 = true := join 32 8589934574 (by decide +kernel) v17179869148 v17179869149
theorem v34359738300 : checked 34 34359738300 = true := by decide +kernel
theorem v68719476602 : checked 35 68719476602 = true := by decide +kernel
theorem v137438953206 : checked 36 137438953206 = true := by decide +kernel
theorem v274877906414 : checked 37 274877906414 = true := by decide +kernel
theorem v549755812830 : checked 38 549755812830 = true := by decide +kernel
theorem v1099511625662 : checked 39 1099511625662 = true := by decide +kernel
theorem v2199023251326 : checked 40 2199023251326 = true := by decide +kernel
theorem v4398046502654 : checked 41 4398046502654 = true := by decide +kernel
theorem v4398046502655 : checked 41 4398046502655 = true := by decide +kernel
theorem v2199023251327 : checked 40 2199023251327 = true := join 40 2199023251327 (by decide +kernel) v4398046502654 v4398046502655
theorem v1099511625663 : checked 39 1099511625663 = true := join 39 1099511625663 (by decide +kernel) v2199023251326 v2199023251327
theorem v549755812831 : checked 38 549755812831 = true := join 38 549755812831 (by decide +kernel) v1099511625662 v1099511625663
theorem v274877906415 : checked 37 274877906415 = true := join 37 274877906415 (by decide +kernel) v549755812830 v549755812831
theorem v137438953207 : checked 36 137438953207 = true := join 36 137438953207 (by decide +kernel) v274877906414 v274877906415
theorem v68719476603 : checked 35 68719476603 = true := join 35 68719476603 (by decide +kernel) v137438953206 v137438953207
theorem v34359738301 : checked 34 34359738301 = true := join 34 34359738301 (by decide +kernel) v68719476602 v68719476603
theorem v17179869150 : checked 33 17179869150 = true := join 33 17179869150 (by decide +kernel) v34359738300 v34359738301
theorem v68719476604 : checked 35 68719476604 = true := by decide +kernel
theorem v137438953210 : checked 36 137438953210 = true := by decide +kernel
theorem v274877906422 : checked 37 274877906422 = true := by decide +kernel
theorem v549755812846 : checked 38 549755812846 = true := by decide +kernel
theorem v1099511625694 : checked 39 1099511625694 = true := by decide +kernel
theorem v2199023251390 : checked 40 2199023251390 = true := by decide +kernel
theorem v4398046502782 : checked 41 4398046502782 = true := by decide +kernel
theorem v4398046502783 : checked 41 4398046502783 = true := by decide +kernel
theorem v2199023251391 : checked 40 2199023251391 = true := join 40 2199023251391 (by decide +kernel) v4398046502782 v4398046502783
theorem v1099511625695 : checked 39 1099511625695 = true := join 39 1099511625695 (by decide +kernel) v2199023251390 v2199023251391
theorem v549755812847 : checked 38 549755812847 = true := join 38 549755812847 (by decide +kernel) v1099511625694 v1099511625695
theorem v274877906423 : checked 37 274877906423 = true := join 37 274877906423 (by decide +kernel) v549755812846 v549755812847
theorem v137438953211 : checked 36 137438953211 = true := join 36 137438953211 (by decide +kernel) v274877906422 v274877906423
theorem v68719476605 : checked 35 68719476605 = true := join 35 68719476605 (by decide +kernel) v137438953210 v137438953211
theorem v34359738302 : checked 34 34359738302 = true := join 34 34359738302 (by decide +kernel) v68719476604 v68719476605
theorem v137438953212 : checked 36 137438953212 = true := by decide +kernel
theorem v274877906426 : checked 37 274877906426 = true := by decide +kernel
theorem v549755812854 : checked 38 549755812854 = true := by decide +kernel
theorem v1099511625710 : checked 39 1099511625710 = true := by decide +kernel
theorem v2199023251422 : checked 40 2199023251422 = true := by decide +kernel
theorem v4398046502846 : checked 41 4398046502846 = true := by decide +kernel
theorem v4398046502847 : checked 41 4398046502847 = true := by decide +kernel
theorem v2199023251423 : checked 40 2199023251423 = true := join 40 2199023251423 (by decide +kernel) v4398046502846 v4398046502847
theorem v1099511625711 : checked 39 1099511625711 = true := join 39 1099511625711 (by decide +kernel) v2199023251422 v2199023251423
theorem v549755812855 : checked 38 549755812855 = true := join 38 549755812855 (by decide +kernel) v1099511625710 v1099511625711
theorem v274877906427 : checked 37 274877906427 = true := join 37 274877906427 (by decide +kernel) v549755812854 v549755812855
theorem v137438953213 : checked 36 137438953213 = true := join 36 137438953213 (by decide +kernel) v274877906426 v274877906427
theorem v68719476606 : checked 35 68719476606 = true := join 35 68719476606 (by decide +kernel) v137438953212 v137438953213
theorem v274877906428 : checked 37 274877906428 = true := by decide +kernel
theorem v549755812858 : checked 38 549755812858 = true := by decide +kernel
theorem v1099511625718 : checked 39 1099511625718 = true := by decide +kernel
theorem v2199023251438 : checked 40 2199023251438 = true := by decide +kernel
theorem v4398046502878 : checked 41 4398046502878 = true := by decide +kernel
theorem v4398046502879 : checked 41 4398046502879 = true := by decide +kernel
theorem v2199023251439 : checked 40 2199023251439 = true := join 40 2199023251439 (by decide +kernel) v4398046502878 v4398046502879
theorem v1099511625719 : checked 39 1099511625719 = true := join 39 1099511625719 (by decide +kernel) v2199023251438 v2199023251439
theorem v549755812859 : checked 38 549755812859 = true := join 38 549755812859 (by decide +kernel) v1099511625718 v1099511625719
theorem v274877906429 : checked 37 274877906429 = true := join 37 274877906429 (by decide +kernel) v549755812858 v549755812859
theorem v137438953214 : checked 36 137438953214 = true := join 36 137438953214 (by decide +kernel) v274877906428 v274877906429
theorem v549755812860 : checked 38 549755812860 = true := by decide +kernel
theorem v1099511625722 : checked 39 1099511625722 = true := by decide +kernel
theorem v2199023251446 : checked 40 2199023251446 = true := by decide +kernel
theorem v4398046502894 : checked 41 4398046502894 = true := by decide +kernel
theorem v4398046502895 : checked 41 4398046502895 = true := by decide +kernel
theorem v2199023251447 : checked 40 2199023251447 = true := join 40 2199023251447 (by decide +kernel) v4398046502894 v4398046502895
theorem v1099511625723 : checked 39 1099511625723 = true := join 39 1099511625723 (by decide +kernel) v2199023251446 v2199023251447
theorem v549755812861 : checked 38 549755812861 = true := join 38 549755812861 (by decide +kernel) v1099511625722 v1099511625723
theorem v274877906430 : checked 37 274877906430 = true := join 37 274877906430 (by decide +kernel) v549755812860 v549755812861
theorem v1099511625724 : checked 39 1099511625724 = true := by decide +kernel
theorem v2199023251450 : checked 40 2199023251450 = true := by decide +kernel
theorem v4398046502902 : checked 41 4398046502902 = true := by decide +kernel
theorem v4398046502903 : checked 41 4398046502903 = true := by decide +kernel
theorem v2199023251451 : checked 40 2199023251451 = true := join 40 2199023251451 (by decide +kernel) v4398046502902 v4398046502903
theorem v1099511625725 : checked 39 1099511625725 = true := join 39 1099511625725 (by decide +kernel) v2199023251450 v2199023251451
theorem v549755812862 : checked 38 549755812862 = true := join 38 549755812862 (by decide +kernel) v1099511625724 v1099511625725
theorem v2199023251452 : checked 40 2199023251452 = true := by decide +kernel
theorem v4398046502906 : checked 41 4398046502906 = true := by decide +kernel
theorem v8796093005814 : checked 42 8796093005814 = true := by decide +kernel
theorem v8796093005815 : checked 42 8796093005815 = true := by decide +kernel
theorem v4398046502907 : checked 41 4398046502907 = true := join 41 4398046502907 (by decide +kernel) v8796093005814 v8796093005815
theorem v2199023251453 : checked 40 2199023251453 = true := join 40 2199023251453 (by decide +kernel) v4398046502906 v4398046502907
theorem v1099511625726 : checked 39 1099511625726 = true := join 39 1099511625726 (by decide +kernel) v2199023251452 v2199023251453
theorem v4398046502908 : checked 41 4398046502908 = true := by decide +kernel
theorem v8796093005818 : checked 42 8796093005818 = true := by decide +kernel
theorem v8796093005819 : checked 42 8796093005819 = true := by decide +kernel
theorem v4398046502909 : checked 41 4398046502909 = true := join 41 4398046502909 (by decide +kernel) v8796093005818 v8796093005819
theorem v2199023251454 : checked 40 2199023251454 = true := join 40 2199023251454 (by decide +kernel) v4398046502908 v4398046502909
theorem v8796093005820 : checked 42 8796093005820 = true := by decide +kernel
theorem v8796093005821 : checked 42 8796093005821 = true := by decide +kernel
theorem v4398046502910 : checked 41 4398046502910 = true := join 41 4398046502910 (by decide +kernel) v8796093005820 v8796093005821
theorem v8796093005822 : checked 42 8796093005822 = true := by decide +kernel
theorem v17592186011646 : checked 43 17592186011646 = true := by decide +kernel
theorem v35184372023294 : checked 44 35184372023294 = true := by decide +kernel
theorem v70368744046590 : checked 45 70368744046590 = true := by decide +kernel
theorem v140737488093182 : checked 46 140737488093182 = true := by decide +kernel
theorem v281474976186366 : checked 47 281474976186366 = true := by decide +kernel
theorem v562949952372734 : checked 48 562949952372734 = true := by decide +kernel
theorem v1125899904745470 : checked 49 1125899904745470 = true := by decide +kernel
theorem v2251799809490942 : checked 50 2251799809490942 = true := by decide +kernel
theorem v4503599618981886 : checked 51 4503599618981886 = true := by decide +kernel
theorem v9007199237963774 : checked 52 9007199237963774 = true := by decide +kernel
theorem v18014398475927550 : checked 53 18014398475927550 = true := by decide +kernel
theorem v36028796951855102 : checked 54 36028796951855102 = true := by decide +kernel
theorem v36028796951855103 : checked 54 36028796951855103 = true := by decide +kernel
theorem v18014398475927551 : checked 53 18014398475927551 = true := join 53 18014398475927551 (by decide +kernel) v36028796951855102 v36028796951855103
theorem v9007199237963775 : checked 52 9007199237963775 = true := join 52 9007199237963775 (by decide +kernel) v18014398475927550 v18014398475927551
theorem v4503599618981887 : checked 51 4503599618981887 = true := join 51 4503599618981887 (by decide +kernel) v9007199237963774 v9007199237963775
theorem v2251799809490943 : checked 50 2251799809490943 = true := join 50 2251799809490943 (by decide +kernel) v4503599618981886 v4503599618981887
theorem v1125899904745471 : checked 49 1125899904745471 = true := join 49 1125899904745471 (by decide +kernel) v2251799809490942 v2251799809490943
theorem v562949952372735 : checked 48 562949952372735 = true := join 48 562949952372735 (by decide +kernel) v1125899904745470 v1125899904745471
theorem v281474976186367 : checked 47 281474976186367 = true := join 47 281474976186367 (by decide +kernel) v562949952372734 v562949952372735
theorem v140737488093183 : checked 46 140737488093183 = true := join 46 140737488093183 (by decide +kernel) v281474976186366 v281474976186367
theorem v70368744046591 : checked 45 70368744046591 = true := join 45 70368744046591 (by decide +kernel) v140737488093182 v140737488093183
theorem v35184372023295 : checked 44 35184372023295 = true := join 44 35184372023295 (by decide +kernel) v70368744046590 v70368744046591
theorem v17592186011647 : checked 43 17592186011647 = true := join 43 17592186011647 (by decide +kernel) v35184372023294 v35184372023295
theorem v8796093005823 : checked 42 8796093005823 = true := join 42 8796093005823 (by decide +kernel) v17592186011646 v17592186011647
theorem v4398046502911 : checked 41 4398046502911 = true := join 41 4398046502911 (by decide +kernel) v8796093005822 v8796093005823
theorem v2199023251455 : checked 40 2199023251455 = true := join 40 2199023251455 (by decide +kernel) v4398046502910 v4398046502911
theorem v1099511625727 : checked 39 1099511625727 = true := join 39 1099511625727 (by decide +kernel) v2199023251454 v2199023251455
theorem v549755812863 : checked 38 549755812863 = true := join 38 549755812863 (by decide +kernel) v1099511625726 v1099511625727
theorem v274877906431 : checked 37 274877906431 = true := join 37 274877906431 (by decide +kernel) v549755812862 v549755812863
theorem v137438953215 : checked 36 137438953215 = true := join 36 137438953215 (by decide +kernel) v274877906430 v274877906431
theorem v68719476607 : checked 35 68719476607 = true := join 35 68719476607 (by decide +kernel) v137438953214 v137438953215
theorem v34359738303 : checked 34 34359738303 = true := join 34 34359738303 (by decide +kernel) v68719476606 v68719476607
theorem v17179869151 : checked 33 17179869151 = true := join 33 17179869151 (by decide +kernel) v34359738302 v34359738303
theorem v8589934575 : checked 32 8589934575 = true := join 32 8589934575 (by decide +kernel) v17179869150 v17179869151
theorem v4294967287 : checked 31 4294967287 = true := join 31 4294967287 (by decide +kernel) v8589934574 v8589934575
theorem v2147483643 : checked 30 2147483643 = true := join 30 2147483643 (by decide +kernel) v4294967286 v4294967287
theorem v1073741821 : checked 29 1073741821 = true := join 29 1073741821 (by decide +kernel) v2147483642 v2147483643
theorem v536870910 : checked 28 536870910 = true := join 28 536870910 (by decide +kernel) v1073741820 v1073741821

end Erdos789
