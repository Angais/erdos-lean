import ErdosNotes.P789.Input

set_option maxRecDepth 8192
set_option maxHeartbeats 0
namespace Erdos789

theorem v7132 : checked 12 7132 = true := by decide +kernel
theorem v14266 : checked 13 14266 = true := by decide +kernel
theorem v28534 : checked 14 28534 = true := by decide +kernel
theorem v57070 : checked 15 57070 = true := by decide +kernel
theorem v114142 : checked 16 114142 = true := by decide +kernel
theorem v228286 : checked 17 228286 = true := by decide +kernel
theorem v456574 : checked 18 456574 = true := by decide +kernel
theorem v913150 : checked 19 913150 = true := by decide +kernel
theorem v1826302 : checked 20 1826302 = true := by decide +kernel
theorem v3652606 : checked 21 3652606 = true := by decide +kernel
theorem v7305214 : checked 22 7305214 = true := by decide +kernel
theorem v14610430 : checked 23 14610430 = true := by decide +kernel
theorem v29220862 : checked 24 29220862 = true := by decide +kernel
theorem v58441726 : checked 25 58441726 = true := by decide +kernel
theorem v116883454 : checked 26 116883454 = true := by decide +kernel
theorem v116883455 : checked 26 116883455 = true := by decide +kernel
theorem v58441727 : checked 25 58441727 = true := join 25 58441727 (by decide +kernel) v116883454 v116883455
theorem v29220863 : checked 24 29220863 = true := join 24 29220863 (by decide +kernel) v58441726 v58441727
theorem v14610431 : checked 23 14610431 = true := join 23 14610431 (by decide +kernel) v29220862 v29220863
theorem v7305215 : checked 22 7305215 = true := join 22 7305215 (by decide +kernel) v14610430 v14610431
theorem v3652607 : checked 21 3652607 = true := join 21 3652607 (by decide +kernel) v7305214 v7305215
theorem v1826303 : checked 20 1826303 = true := join 20 1826303 (by decide +kernel) v3652606 v3652607
theorem v913151 : checked 19 913151 = true := join 19 913151 (by decide +kernel) v1826302 v1826303
theorem v456575 : checked 18 456575 = true := join 18 456575 (by decide +kernel) v913150 v913151
theorem v228287 : checked 17 228287 = true := join 17 228287 (by decide +kernel) v456574 v456575
theorem v114143 : checked 16 114143 = true := join 16 114143 (by decide +kernel) v228286 v228287
theorem v57071 : checked 15 57071 = true := join 15 57071 (by decide +kernel) v114142 v114143
theorem v28535 : checked 14 28535 = true := join 14 28535 (by decide +kernel) v57070 v57071
theorem v14267 : checked 13 14267 = true := join 13 14267 (by decide +kernel) v28534 v28535
theorem v7133 : checked 12 7133 = true := join 12 7133 (by decide +kernel) v14266 v14267
theorem v3566 : checked 11 3566 = true := join 11 3566 (by decide +kernel) v7132 v7133
theorem v14268 : checked 13 14268 = true := by decide +kernel
theorem v28538 : checked 14 28538 = true := by decide +kernel
theorem v57078 : checked 15 57078 = true := by decide +kernel
theorem v114158 : checked 16 114158 = true := by decide +kernel
theorem v228318 : checked 17 228318 = true := by decide +kernel
theorem v456638 : checked 18 456638 = true := by decide +kernel
theorem v913278 : checked 19 913278 = true := by decide +kernel
theorem v1826558 : checked 20 1826558 = true := by decide +kernel
theorem v3653118 : checked 21 3653118 = true := by decide +kernel
theorem v7306238 : checked 22 7306238 = true := by decide +kernel
theorem v7306239 : checked 22 7306239 = true := by decide +kernel
theorem v3653119 : checked 21 3653119 = true := join 21 3653119 (by decide +kernel) v7306238 v7306239
theorem v1826559 : checked 20 1826559 = true := join 20 1826559 (by decide +kernel) v3653118 v3653119
theorem v913279 : checked 19 913279 = true := join 19 913279 (by decide +kernel) v1826558 v1826559
theorem v456639 : checked 18 456639 = true := join 18 456639 (by decide +kernel) v913278 v913279
theorem v228319 : checked 17 228319 = true := join 17 228319 (by decide +kernel) v456638 v456639
theorem v114159 : checked 16 114159 = true := join 16 114159 (by decide +kernel) v228318 v228319
theorem v57079 : checked 15 57079 = true := join 15 57079 (by decide +kernel) v114158 v114159
theorem v28539 : checked 14 28539 = true := join 14 28539 (by decide +kernel) v57078 v57079
theorem v14269 : checked 13 14269 = true := join 13 14269 (by decide +kernel) v28538 v28539
theorem v7134 : checked 12 7134 = true := join 12 7134 (by decide +kernel) v14268 v14269
theorem v28540 : checked 14 28540 = true := by decide +kernel
theorem v57082 : checked 15 57082 = true := by decide +kernel
theorem v114166 : checked 16 114166 = true := by decide +kernel
theorem v228334 : checked 17 228334 = true := by decide +kernel
theorem v456670 : checked 18 456670 = true := by decide +kernel
theorem v913342 : checked 19 913342 = true := by decide +kernel
theorem v1826686 : checked 20 1826686 = true := by decide +kernel
theorem v3653374 : checked 21 3653374 = true := by decide +kernel
theorem v7306750 : checked 22 7306750 = true := by decide +kernel
theorem v14613502 : checked 23 14613502 = true := by decide +kernel
theorem v14613503 : checked 23 14613503 = true := by decide +kernel
theorem v7306751 : checked 22 7306751 = true := join 22 7306751 (by decide +kernel) v14613502 v14613503
theorem v3653375 : checked 21 3653375 = true := join 21 3653375 (by decide +kernel) v7306750 v7306751
theorem v1826687 : checked 20 1826687 = true := join 20 1826687 (by decide +kernel) v3653374 v3653375
theorem v913343 : checked 19 913343 = true := join 19 913343 (by decide +kernel) v1826686 v1826687
theorem v456671 : checked 18 456671 = true := join 18 456671 (by decide +kernel) v913342 v913343
theorem v228335 : checked 17 228335 = true := join 17 228335 (by decide +kernel) v456670 v456671
theorem v114167 : checked 16 114167 = true := join 16 114167 (by decide +kernel) v228334 v228335
theorem v57083 : checked 15 57083 = true := join 15 57083 (by decide +kernel) v114166 v114167
theorem v28541 : checked 14 28541 = true := join 14 28541 (by decide +kernel) v57082 v57083
theorem v14270 : checked 13 14270 = true := join 13 14270 (by decide +kernel) v28540 v28541
theorem v57084 : checked 15 57084 = true := by decide +kernel
theorem v114170 : checked 16 114170 = true := by decide +kernel
theorem v228342 : checked 17 228342 = true := by decide +kernel
theorem v456686 : checked 18 456686 = true := by decide +kernel
theorem v913374 : checked 19 913374 = true := by decide +kernel
theorem v1826750 : checked 20 1826750 = true := by decide +kernel
theorem v3653502 : checked 21 3653502 = true := by decide +kernel
theorem v7307006 : checked 22 7307006 = true := by decide +kernel
theorem v14614014 : checked 23 14614014 = true := by decide +kernel
theorem v29228030 : checked 24 29228030 = true := by decide +kernel
theorem v29228031 : checked 24 29228031 = true := by decide +kernel
theorem v14614015 : checked 23 14614015 = true := join 23 14614015 (by decide +kernel) v29228030 v29228031
theorem v7307007 : checked 22 7307007 = true := join 22 7307007 (by decide +kernel) v14614014 v14614015
theorem v3653503 : checked 21 3653503 = true := join 21 3653503 (by decide +kernel) v7307006 v7307007
theorem v1826751 : checked 20 1826751 = true := join 20 1826751 (by decide +kernel) v3653502 v3653503
theorem v913375 : checked 19 913375 = true := join 19 913375 (by decide +kernel) v1826750 v1826751
theorem v456687 : checked 18 456687 = true := join 18 456687 (by decide +kernel) v913374 v913375
theorem v228343 : checked 17 228343 = true := join 17 228343 (by decide +kernel) v456686 v456687
theorem v114171 : checked 16 114171 = true := join 16 114171 (by decide +kernel) v228342 v228343
theorem v57085 : checked 15 57085 = true := join 15 57085 (by decide +kernel) v114170 v114171
theorem v28542 : checked 14 28542 = true := join 14 28542 (by decide +kernel) v57084 v57085
theorem v114172 : checked 16 114172 = true := by decide +kernel
theorem v228346 : checked 17 228346 = true := by decide +kernel
theorem v456694 : checked 18 456694 = true := by decide +kernel
theorem v913390 : checked 19 913390 = true := by decide +kernel
theorem v1826782 : checked 20 1826782 = true := by decide +kernel
theorem v3653566 : checked 21 3653566 = true := by decide +kernel
theorem v7307134 : checked 22 7307134 = true := by decide +kernel
theorem v14614270 : checked 23 14614270 = true := by decide +kernel
theorem v29228542 : checked 24 29228542 = true := by decide +kernel
theorem v58457086 : checked 25 58457086 = true := by decide +kernel
theorem v58457087 : checked 25 58457087 = true := by decide +kernel
theorem v29228543 : checked 24 29228543 = true := join 24 29228543 (by decide +kernel) v58457086 v58457087
theorem v14614271 : checked 23 14614271 = true := join 23 14614271 (by decide +kernel) v29228542 v29228543
theorem v7307135 : checked 22 7307135 = true := join 22 7307135 (by decide +kernel) v14614270 v14614271
theorem v3653567 : checked 21 3653567 = true := join 21 3653567 (by decide +kernel) v7307134 v7307135
theorem v1826783 : checked 20 1826783 = true := join 20 1826783 (by decide +kernel) v3653566 v3653567
theorem v913391 : checked 19 913391 = true := join 19 913391 (by decide +kernel) v1826782 v1826783
theorem v456695 : checked 18 456695 = true := join 18 456695 (by decide +kernel) v913390 v913391
theorem v228347 : checked 17 228347 = true := join 17 228347 (by decide +kernel) v456694 v456695
theorem v114173 : checked 16 114173 = true := join 16 114173 (by decide +kernel) v228346 v228347
theorem v57086 : checked 15 57086 = true := join 15 57086 (by decide +kernel) v114172 v114173
theorem v228348 : checked 17 228348 = true := by decide +kernel
theorem v456698 : checked 18 456698 = true := by decide +kernel
theorem v913398 : checked 19 913398 = true := by decide +kernel
theorem v1826798 : checked 20 1826798 = true := by decide +kernel
theorem v3653598 : checked 21 3653598 = true := by decide +kernel
theorem v3653599 : checked 21 3653599 = true := by decide +kernel
theorem v1826799 : checked 20 1826799 = true := join 20 1826799 (by decide +kernel) v3653598 v3653599
theorem v913399 : checked 19 913399 = true := join 19 913399 (by decide +kernel) v1826798 v1826799
theorem v456699 : checked 18 456699 = true := join 18 456699 (by decide +kernel) v913398 v913399
theorem v228349 : checked 17 228349 = true := join 17 228349 (by decide +kernel) v456698 v456699
theorem v114174 : checked 16 114174 = true := join 16 114174 (by decide +kernel) v228348 v228349
theorem v456700 : checked 18 456700 = true := by decide +kernel
theorem v913402 : checked 19 913402 = true := by decide +kernel
theorem v1826806 : checked 20 1826806 = true := by decide +kernel
theorem v3653614 : checked 21 3653614 = true := by decide +kernel
theorem v7307230 : checked 22 7307230 = true := by decide +kernel
theorem v14614462 : checked 23 14614462 = true := by decide +kernel
theorem v29228926 : checked 24 29228926 = true := by decide +kernel
theorem v58457854 : checked 25 58457854 = true := by decide +kernel
theorem v116915710 : checked 26 116915710 = true := by decide +kernel
theorem v233831422 : checked 27 233831422 = true := by decide +kernel
theorem v467662846 : checked 28 467662846 = true := by decide +kernel
theorem v935325694 : checked 29 935325694 = true := by decide +kernel
theorem v1870651390 : checked 30 1870651390 = true := by decide +kernel
theorem v3741302782 : checked 31 3741302782 = true := by decide +kernel
theorem v3741302783 : checked 31 3741302783 = true := by decide +kernel
theorem v1870651391 : checked 30 1870651391 = true := join 30 1870651391 (by decide +kernel) v3741302782 v3741302783
theorem v935325695 : checked 29 935325695 = true := join 29 935325695 (by decide +kernel) v1870651390 v1870651391
theorem v467662847 : checked 28 467662847 = true := join 28 467662847 (by decide +kernel) v935325694 v935325695
theorem v233831423 : checked 27 233831423 = true := join 27 233831423 (by decide +kernel) v467662846 v467662847
theorem v116915711 : checked 26 116915711 = true := join 26 116915711 (by decide +kernel) v233831422 v233831423
theorem v58457855 : checked 25 58457855 = true := join 25 58457855 (by decide +kernel) v116915710 v116915711
theorem v29228927 : checked 24 29228927 = true := join 24 29228927 (by decide +kernel) v58457854 v58457855
theorem v14614463 : checked 23 14614463 = true := join 23 14614463 (by decide +kernel) v29228926 v29228927
theorem v7307231 : checked 22 7307231 = true := join 22 7307231 (by decide +kernel) v14614462 v14614463
theorem v3653615 : checked 21 3653615 = true := join 21 3653615 (by decide +kernel) v7307230 v7307231
theorem v1826807 : checked 20 1826807 = true := join 20 1826807 (by decide +kernel) v3653614 v3653615
theorem v913403 : checked 19 913403 = true := join 19 913403 (by decide +kernel) v1826806 v1826807
theorem v456701 : checked 18 456701 = true := join 18 456701 (by decide +kernel) v913402 v913403
theorem v228350 : checked 17 228350 = true := join 17 228350 (by decide +kernel) v456700 v456701
theorem v913404 : checked 19 913404 = true := by decide +kernel
theorem v913405 : checked 19 913405 = true := by decide +kernel
theorem v456702 : checked 18 456702 = true := join 18 456702 (by decide +kernel) v913404 v913405
theorem v1826812 : checked 20 1826812 = true := by decide +kernel
theorem v3653626 : checked 21 3653626 = true := by decide +kernel
theorem v7307254 : checked 22 7307254 = true := by decide +kernel
theorem v14614510 : checked 23 14614510 = true := by decide +kernel
theorem v29229022 : checked 24 29229022 = true := by decide +kernel
theorem v58458046 : checked 25 58458046 = true := by decide +kernel
theorem v58458047 : checked 25 58458047 = true := by decide +kernel
theorem v29229023 : checked 24 29229023 = true := join 24 29229023 (by decide +kernel) v58458046 v58458047
theorem v14614511 : checked 23 14614511 = true := join 23 14614511 (by decide +kernel) v29229022 v29229023
theorem v7307255 : checked 22 7307255 = true := join 22 7307255 (by decide +kernel) v14614510 v14614511
theorem v3653627 : checked 21 3653627 = true := join 21 3653627 (by decide +kernel) v7307254 v7307255
theorem v1826813 : checked 20 1826813 = true := join 20 1826813 (by decide +kernel) v3653626 v3653627
theorem v913406 : checked 19 913406 = true := join 19 913406 (by decide +kernel) v1826812 v1826813
theorem v3653628 : checked 21 3653628 = true := by decide +kernel
theorem v7307258 : checked 22 7307258 = true := by decide +kernel
theorem v14614518 : checked 23 14614518 = true := by decide +kernel
theorem v29229038 : checked 24 29229038 = true := by decide +kernel
theorem v29229039 : checked 24 29229039 = true := by decide +kernel
theorem v14614519 : checked 23 14614519 = true := join 23 14614519 (by decide +kernel) v29229038 v29229039
theorem v7307259 : checked 22 7307259 = true := join 22 7307259 (by decide +kernel) v14614518 v14614519
theorem v3653629 : checked 21 3653629 = true := join 21 3653629 (by decide +kernel) v7307258 v7307259
theorem v1826814 : checked 20 1826814 = true := join 20 1826814 (by decide +kernel) v3653628 v3653629
theorem v7307260 : checked 22 7307260 = true := by decide +kernel
theorem v14614522 : checked 23 14614522 = true := by decide +kernel
theorem v14614523 : checked 23 14614523 = true := by decide +kernel
theorem v7307261 : checked 22 7307261 = true := join 22 7307261 (by decide +kernel) v14614522 v14614523
theorem v3653630 : checked 21 3653630 = true := join 21 3653630 (by decide +kernel) v7307260 v7307261
theorem v7307262 : checked 22 7307262 = true := by decide +kernel
theorem v29229052 : checked 24 29229052 = true := by decide +kernel
theorem v58458106 : checked 25 58458106 = true := by decide +kernel
theorem v58458107 : checked 25 58458107 = true := by decide +kernel
theorem v29229053 : checked 24 29229053 = true := join 24 29229053 (by decide +kernel) v58458106 v58458107
theorem v14614526 : checked 23 14614526 = true := join 23 14614526 (by decide +kernel) v29229052 v29229053
theorem v29229054 : checked 24 29229054 = true := by decide +kernel
theorem v58458110 : checked 25 58458110 = true := by decide +kernel
theorem v116916222 : checked 26 116916222 = true := by decide +kernel
theorem v233832446 : checked 27 233832446 = true := by decide +kernel
theorem v467664894 : checked 28 467664894 = true := by decide +kernel
theorem v935329790 : checked 29 935329790 = true := by decide +kernel
theorem v1870659582 : checked 30 1870659582 = true := by decide +kernel
theorem v3741319166 : checked 31 3741319166 = true := by decide +kernel
theorem v7482638334 : checked 32 7482638334 = true := by decide +kernel
theorem v14965276670 : checked 33 14965276670 = true := by decide +kernel
theorem v29930553342 : checked 34 29930553342 = true := by decide +kernel
theorem v59861106686 : checked 35 59861106686 = true := by decide +kernel
theorem v119722213374 : checked 36 119722213374 = true := by decide +kernel
theorem v239444426750 : checked 37 239444426750 = true := by decide +kernel
theorem v478888853502 : checked 38 478888853502 = true := by decide +kernel
theorem v957777707006 : checked 39 957777707006 = true := by decide +kernel
theorem v1915555414014 : checked 40 1915555414014 = true := by decide +kernel
theorem v3831110828030 : checked 41 3831110828030 = true := by decide +kernel
theorem v7662221656062 : checked 42 7662221656062 = true := by decide +kernel
theorem v15324443312126 : checked 43 15324443312126 = true := by decide +kernel
theorem v30648886624254 : checked 44 30648886624254 = true := by decide +kernel
theorem v61297773248510 : checked 45 61297773248510 = true := by decide +kernel
theorem v122595546497022 : checked 46 122595546497022 = true := by decide +kernel
theorem v245191092994046 : checked 47 245191092994046 = true := by decide +kernel
theorem v245191092994047 : checked 47 245191092994047 = true := by decide +kernel
theorem v122595546497023 : checked 46 122595546497023 = true := join 46 122595546497023 (by decide +kernel) v245191092994046 v245191092994047
theorem v61297773248511 : checked 45 61297773248511 = true := join 45 61297773248511 (by decide +kernel) v122595546497022 v122595546497023
theorem v30648886624255 : checked 44 30648886624255 = true := join 44 30648886624255 (by decide +kernel) v61297773248510 v61297773248511
theorem v15324443312127 : checked 43 15324443312127 = true := join 43 15324443312127 (by decide +kernel) v30648886624254 v30648886624255
theorem v7662221656063 : checked 42 7662221656063 = true := join 42 7662221656063 (by decide +kernel) v15324443312126 v15324443312127
theorem v3831110828031 : checked 41 3831110828031 = true := join 41 3831110828031 (by decide +kernel) v7662221656062 v7662221656063
theorem v1915555414015 : checked 40 1915555414015 = true := join 40 1915555414015 (by decide +kernel) v3831110828030 v3831110828031
theorem v957777707007 : checked 39 957777707007 = true := join 39 957777707007 (by decide +kernel) v1915555414014 v1915555414015
theorem v478888853503 : checked 38 478888853503 = true := join 38 478888853503 (by decide +kernel) v957777707006 v957777707007
theorem v239444426751 : checked 37 239444426751 = true := join 37 239444426751 (by decide +kernel) v478888853502 v478888853503
theorem v119722213375 : checked 36 119722213375 = true := join 36 119722213375 (by decide +kernel) v239444426750 v239444426751
theorem v59861106687 : checked 35 59861106687 = true := join 35 59861106687 (by decide +kernel) v119722213374 v119722213375
theorem v29930553343 : checked 34 29930553343 = true := join 34 29930553343 (by decide +kernel) v59861106686 v59861106687
theorem v14965276671 : checked 33 14965276671 = true := join 33 14965276671 (by decide +kernel) v29930553342 v29930553343
theorem v7482638335 : checked 32 7482638335 = true := join 32 7482638335 (by decide +kernel) v14965276670 v14965276671
theorem v3741319167 : checked 31 3741319167 = true := join 31 3741319167 (by decide +kernel) v7482638334 v7482638335
theorem v1870659583 : checked 30 1870659583 = true := join 30 1870659583 (by decide +kernel) v3741319166 v3741319167
theorem v935329791 : checked 29 935329791 = true := join 29 935329791 (by decide +kernel) v1870659582 v1870659583
theorem v467664895 : checked 28 467664895 = true := join 28 467664895 (by decide +kernel) v935329790 v935329791
theorem v233832447 : checked 27 233832447 = true := join 27 233832447 (by decide +kernel) v467664894 v467664895
theorem v116916223 : checked 26 116916223 = true := join 26 116916223 (by decide +kernel) v233832446 v233832447
theorem v58458111 : checked 25 58458111 = true := join 25 58458111 (by decide +kernel) v116916222 v116916223
theorem v29229055 : checked 24 29229055 = true := join 24 29229055 (by decide +kernel) v58458110 v58458111
theorem v14614527 : checked 23 14614527 = true := join 23 14614527 (by decide +kernel) v29229054 v29229055
theorem v7307263 : checked 22 7307263 = true := join 22 7307263 (by decide +kernel) v14614526 v14614527
theorem v3653631 : checked 21 3653631 = true := join 21 3653631 (by decide +kernel) v7307262 v7307263
theorem v1826815 : checked 20 1826815 = true := join 20 1826815 (by decide +kernel) v3653630 v3653631
theorem v913407 : checked 19 913407 = true := join 19 913407 (by decide +kernel) v1826814 v1826815
theorem v456703 : checked 18 456703 = true := join 18 456703 (by decide +kernel) v913406 v913407
theorem v228351 : checked 17 228351 = true := join 17 228351 (by decide +kernel) v456702 v456703
theorem v114175 : checked 16 114175 = true := join 16 114175 (by decide +kernel) v228350 v228351
theorem v57087 : checked 15 57087 = true := join 15 57087 (by decide +kernel) v114174 v114175
theorem v28543 : checked 14 28543 = true := join 14 28543 (by decide +kernel) v57086 v57087
theorem v14271 : checked 13 14271 = true := join 13 14271 (by decide +kernel) v28542 v28543
theorem v7135 : checked 12 7135 = true := join 12 7135 (by decide +kernel) v14270 v14271
theorem v3567 : checked 11 3567 = true := join 11 3567 (by decide +kernel) v7134 v7135
theorem v1783 : checked 10 1783 = true := join 10 1783 (by decide +kernel) v3566 v3567

end Erdos789
