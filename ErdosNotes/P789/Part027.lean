import ErdosNotes.P789.Input

set_option maxRecDepth 8192
set_option maxHeartbeats 0
namespace Erdos789

theorem v50331644 : checked 25 50331644 = true := by decide +kernel
theorem v100663290 : checked 26 100663290 = true := by decide +kernel
theorem v201326582 : checked 27 201326582 = true := by decide +kernel
theorem v402653166 : checked 28 402653166 = true := by decide +kernel
theorem v805306334 : checked 29 805306334 = true := by decide +kernel
theorem v1610612670 : checked 30 1610612670 = true := by decide +kernel
theorem v3221225342 : checked 31 3221225342 = true := by decide +kernel
theorem v6442450686 : checked 32 6442450686 = true := by decide +kernel
theorem v12884901374 : checked 33 12884901374 = true := by decide +kernel
theorem v25769802750 : checked 34 25769802750 = true := by decide +kernel
theorem v51539605502 : checked 35 51539605502 = true := by decide +kernel
theorem v103079211006 : checked 36 103079211006 = true := by decide +kernel
theorem v206158422014 : checked 37 206158422014 = true := by decide +kernel
theorem v412316844030 : checked 38 412316844030 = true := by decide +kernel
theorem v824633688062 : checked 39 824633688062 = true := by decide +kernel
theorem v1649267376126 : checked 40 1649267376126 = true := by decide +kernel
theorem v3298534752254 : checked 41 3298534752254 = true := by decide +kernel
theorem v6597069504510 : checked 42 6597069504510 = true := by decide +kernel
theorem v13194139009022 : checked 43 13194139009022 = true := by decide +kernel
theorem v26388278018046 : checked 44 26388278018046 = true := by decide +kernel
theorem v52776556036094 : checked 45 52776556036094 = true := by decide +kernel
theorem v105553112072190 : checked 46 105553112072190 = true := by decide +kernel
theorem v105553112072191 : checked 46 105553112072191 = true := by decide +kernel
theorem v52776556036095 : checked 45 52776556036095 = true := join 45 52776556036095 (by decide +kernel) v105553112072190 v105553112072191
theorem v26388278018047 : checked 44 26388278018047 = true := join 44 26388278018047 (by decide +kernel) v52776556036094 v52776556036095
theorem v13194139009023 : checked 43 13194139009023 = true := join 43 13194139009023 (by decide +kernel) v26388278018046 v26388278018047
theorem v6597069504511 : checked 42 6597069504511 = true := join 42 6597069504511 (by decide +kernel) v13194139009022 v13194139009023
theorem v3298534752255 : checked 41 3298534752255 = true := join 41 3298534752255 (by decide +kernel) v6597069504510 v6597069504511
theorem v1649267376127 : checked 40 1649267376127 = true := join 40 1649267376127 (by decide +kernel) v3298534752254 v3298534752255
theorem v824633688063 : checked 39 824633688063 = true := join 39 824633688063 (by decide +kernel) v1649267376126 v1649267376127
theorem v412316844031 : checked 38 412316844031 = true := join 38 412316844031 (by decide +kernel) v824633688062 v824633688063
theorem v206158422015 : checked 37 206158422015 = true := join 37 206158422015 (by decide +kernel) v412316844030 v412316844031
theorem v103079211007 : checked 36 103079211007 = true := join 36 103079211007 (by decide +kernel) v206158422014 v206158422015
theorem v51539605503 : checked 35 51539605503 = true := join 35 51539605503 (by decide +kernel) v103079211006 v103079211007
theorem v25769802751 : checked 34 25769802751 = true := join 34 25769802751 (by decide +kernel) v51539605502 v51539605503
theorem v12884901375 : checked 33 12884901375 = true := join 33 12884901375 (by decide +kernel) v25769802750 v25769802751
theorem v6442450687 : checked 32 6442450687 = true := join 32 6442450687 (by decide +kernel) v12884901374 v12884901375
theorem v3221225343 : checked 31 3221225343 = true := join 31 3221225343 (by decide +kernel) v6442450686 v6442450687
theorem v1610612671 : checked 30 1610612671 = true := join 30 1610612671 (by decide +kernel) v3221225342 v3221225343
theorem v805306335 : checked 29 805306335 = true := join 29 805306335 (by decide +kernel) v1610612670 v1610612671
theorem v402653167 : checked 28 402653167 = true := join 28 402653167 (by decide +kernel) v805306334 v805306335
theorem v201326583 : checked 27 201326583 = true := join 27 201326583 (by decide +kernel) v402653166 v402653167
theorem v100663291 : checked 26 100663291 = true := join 26 100663291 (by decide +kernel) v201326582 v201326583
theorem v50331645 : checked 25 50331645 = true := join 25 50331645 (by decide +kernel) v100663290 v100663291
theorem v25165822 : checked 24 25165822 = true := join 24 25165822 (by decide +kernel) v50331644 v50331645
theorem v100663292 : checked 26 100663292 = true := by decide +kernel
theorem v201326586 : checked 27 201326586 = true := by decide +kernel
theorem v402653174 : checked 28 402653174 = true := by decide +kernel
theorem v805306350 : checked 29 805306350 = true := by decide +kernel
theorem v1610612702 : checked 30 1610612702 = true := by decide +kernel
theorem v3221225406 : checked 31 3221225406 = true := by decide +kernel
theorem v6442450814 : checked 32 6442450814 = true := by decide +kernel
theorem v12884901630 : checked 33 12884901630 = true := by decide +kernel
theorem v25769803262 : checked 34 25769803262 = true := by decide +kernel
theorem v51539606526 : checked 35 51539606526 = true := by decide +kernel
theorem v103079213054 : checked 36 103079213054 = true := by decide +kernel
theorem v206158426110 : checked 37 206158426110 = true := by decide +kernel
theorem v412316852222 : checked 38 412316852222 = true := by decide +kernel
theorem v824633704446 : checked 39 824633704446 = true := by decide +kernel
theorem v1649267408894 : checked 40 1649267408894 = true := by decide +kernel
theorem v3298534817790 : checked 41 3298534817790 = true := by decide +kernel
theorem v6597069635582 : checked 42 6597069635582 = true := by decide +kernel
theorem v13194139271166 : checked 43 13194139271166 = true := by decide +kernel
theorem v26388278542334 : checked 44 26388278542334 = true := by decide +kernel
theorem v52776557084670 : checked 45 52776557084670 = true := by decide +kernel
theorem v105553114169342 : checked 46 105553114169342 = true := by decide +kernel
theorem v105553114169343 : checked 46 105553114169343 = true := by decide +kernel
theorem v52776557084671 : checked 45 52776557084671 = true := join 45 52776557084671 (by decide +kernel) v105553114169342 v105553114169343
theorem v26388278542335 : checked 44 26388278542335 = true := join 44 26388278542335 (by decide +kernel) v52776557084670 v52776557084671
theorem v13194139271167 : checked 43 13194139271167 = true := join 43 13194139271167 (by decide +kernel) v26388278542334 v26388278542335
theorem v6597069635583 : checked 42 6597069635583 = true := join 42 6597069635583 (by decide +kernel) v13194139271166 v13194139271167
theorem v3298534817791 : checked 41 3298534817791 = true := join 41 3298534817791 (by decide +kernel) v6597069635582 v6597069635583
theorem v1649267408895 : checked 40 1649267408895 = true := join 40 1649267408895 (by decide +kernel) v3298534817790 v3298534817791
theorem v824633704447 : checked 39 824633704447 = true := join 39 824633704447 (by decide +kernel) v1649267408894 v1649267408895
theorem v412316852223 : checked 38 412316852223 = true := join 38 412316852223 (by decide +kernel) v824633704446 v824633704447
theorem v206158426111 : checked 37 206158426111 = true := join 37 206158426111 (by decide +kernel) v412316852222 v412316852223
theorem v103079213055 : checked 36 103079213055 = true := join 36 103079213055 (by decide +kernel) v206158426110 v206158426111
theorem v51539606527 : checked 35 51539606527 = true := join 35 51539606527 (by decide +kernel) v103079213054 v103079213055
theorem v25769803263 : checked 34 25769803263 = true := join 34 25769803263 (by decide +kernel) v51539606526 v51539606527
theorem v12884901631 : checked 33 12884901631 = true := join 33 12884901631 (by decide +kernel) v25769803262 v25769803263
theorem v6442450815 : checked 32 6442450815 = true := join 32 6442450815 (by decide +kernel) v12884901630 v12884901631
theorem v3221225407 : checked 31 3221225407 = true := join 31 3221225407 (by decide +kernel) v6442450814 v6442450815
theorem v1610612703 : checked 30 1610612703 = true := join 30 1610612703 (by decide +kernel) v3221225406 v3221225407
theorem v805306351 : checked 29 805306351 = true := join 29 805306351 (by decide +kernel) v1610612702 v1610612703
theorem v402653175 : checked 28 402653175 = true := join 28 402653175 (by decide +kernel) v805306350 v805306351
theorem v201326587 : checked 27 201326587 = true := join 27 201326587 (by decide +kernel) v402653174 v402653175
theorem v100663293 : checked 26 100663293 = true := join 26 100663293 (by decide +kernel) v201326586 v201326587
theorem v50331646 : checked 25 50331646 = true := join 25 50331646 (by decide +kernel) v100663292 v100663293
theorem v201326588 : checked 27 201326588 = true := by decide +kernel
theorem v402653178 : checked 28 402653178 = true := by decide +kernel
theorem v805306358 : checked 29 805306358 = true := by decide +kernel
theorem v1610612718 : checked 30 1610612718 = true := by decide +kernel
theorem v3221225438 : checked 31 3221225438 = true := by decide +kernel
theorem v6442450878 : checked 32 6442450878 = true := by decide +kernel
theorem v12884901758 : checked 33 12884901758 = true := by decide +kernel
theorem v25769803518 : checked 34 25769803518 = true := by decide +kernel
theorem v51539607038 : checked 35 51539607038 = true := by decide +kernel
theorem v103079214078 : checked 36 103079214078 = true := by decide +kernel
theorem v206158428158 : checked 37 206158428158 = true := by decide +kernel
theorem v412316856318 : checked 38 412316856318 = true := by decide +kernel
theorem v824633712638 : checked 39 824633712638 = true := by decide +kernel
theorem v1649267425278 : checked 40 1649267425278 = true := by decide +kernel
theorem v3298534850558 : checked 41 3298534850558 = true := by decide +kernel
theorem v6597069701118 : checked 42 6597069701118 = true := by decide +kernel
theorem v13194139402238 : checked 43 13194139402238 = true := by decide +kernel
theorem v26388278804478 : checked 44 26388278804478 = true := by decide +kernel
theorem v52776557608958 : checked 45 52776557608958 = true := by decide +kernel
theorem v52776557608959 : checked 45 52776557608959 = true := by decide +kernel
theorem v26388278804479 : checked 44 26388278804479 = true := join 44 26388278804479 (by decide +kernel) v52776557608958 v52776557608959
theorem v13194139402239 : checked 43 13194139402239 = true := join 43 13194139402239 (by decide +kernel) v26388278804478 v26388278804479
theorem v6597069701119 : checked 42 6597069701119 = true := join 42 6597069701119 (by decide +kernel) v13194139402238 v13194139402239
theorem v3298534850559 : checked 41 3298534850559 = true := join 41 3298534850559 (by decide +kernel) v6597069701118 v6597069701119
theorem v1649267425279 : checked 40 1649267425279 = true := join 40 1649267425279 (by decide +kernel) v3298534850558 v3298534850559
theorem v824633712639 : checked 39 824633712639 = true := join 39 824633712639 (by decide +kernel) v1649267425278 v1649267425279
theorem v412316856319 : checked 38 412316856319 = true := join 38 412316856319 (by decide +kernel) v824633712638 v824633712639
theorem v206158428159 : checked 37 206158428159 = true := join 37 206158428159 (by decide +kernel) v412316856318 v412316856319
theorem v103079214079 : checked 36 103079214079 = true := join 36 103079214079 (by decide +kernel) v206158428158 v206158428159
theorem v51539607039 : checked 35 51539607039 = true := join 35 51539607039 (by decide +kernel) v103079214078 v103079214079
theorem v25769803519 : checked 34 25769803519 = true := join 34 25769803519 (by decide +kernel) v51539607038 v51539607039
theorem v12884901759 : checked 33 12884901759 = true := join 33 12884901759 (by decide +kernel) v25769803518 v25769803519
theorem v6442450879 : checked 32 6442450879 = true := join 32 6442450879 (by decide +kernel) v12884901758 v12884901759
theorem v3221225439 : checked 31 3221225439 = true := join 31 3221225439 (by decide +kernel) v6442450878 v6442450879
theorem v1610612719 : checked 30 1610612719 = true := join 30 1610612719 (by decide +kernel) v3221225438 v3221225439
theorem v805306359 : checked 29 805306359 = true := join 29 805306359 (by decide +kernel) v1610612718 v1610612719
theorem v402653179 : checked 28 402653179 = true := join 28 402653179 (by decide +kernel) v805306358 v805306359
theorem v201326589 : checked 27 201326589 = true := join 27 201326589 (by decide +kernel) v402653178 v402653179
theorem v100663294 : checked 26 100663294 = true := join 26 100663294 (by decide +kernel) v201326588 v201326589
theorem v402653180 : checked 28 402653180 = true := by decide +kernel
theorem v805306362 : checked 29 805306362 = true := by decide +kernel
theorem v1610612726 : checked 30 1610612726 = true := by decide +kernel
theorem v3221225454 : checked 31 3221225454 = true := by decide +kernel
theorem v6442450910 : checked 32 6442450910 = true := by decide +kernel
theorem v12884901822 : checked 33 12884901822 = true := by decide +kernel
theorem v25769803646 : checked 34 25769803646 = true := by decide +kernel
theorem v51539607294 : checked 35 51539607294 = true := by decide +kernel
theorem v103079214590 : checked 36 103079214590 = true := by decide +kernel
theorem v206158429182 : checked 37 206158429182 = true := by decide +kernel
theorem v412316858366 : checked 38 412316858366 = true := by decide +kernel
theorem v824633716734 : checked 39 824633716734 = true := by decide +kernel
theorem v1649267433470 : checked 40 1649267433470 = true := by decide +kernel
theorem v3298534866942 : checked 41 3298534866942 = true := by decide +kernel
theorem v6597069733886 : checked 42 6597069733886 = true := by decide +kernel
theorem v13194139467774 : checked 43 13194139467774 = true := by decide +kernel
theorem v26388278935550 : checked 44 26388278935550 = true := by decide +kernel
theorem v52776557871102 : checked 45 52776557871102 = true := by decide +kernel
theorem v105553115742206 : checked 46 105553115742206 = true := by decide +kernel
theorem v105553115742207 : checked 46 105553115742207 = true := by decide +kernel
theorem v52776557871103 : checked 45 52776557871103 = true := join 45 52776557871103 (by decide +kernel) v105553115742206 v105553115742207
theorem v26388278935551 : checked 44 26388278935551 = true := join 44 26388278935551 (by decide +kernel) v52776557871102 v52776557871103
theorem v13194139467775 : checked 43 13194139467775 = true := join 43 13194139467775 (by decide +kernel) v26388278935550 v26388278935551
theorem v6597069733887 : checked 42 6597069733887 = true := join 42 6597069733887 (by decide +kernel) v13194139467774 v13194139467775
theorem v3298534866943 : checked 41 3298534866943 = true := join 41 3298534866943 (by decide +kernel) v6597069733886 v6597069733887
theorem v1649267433471 : checked 40 1649267433471 = true := join 40 1649267433471 (by decide +kernel) v3298534866942 v3298534866943
theorem v824633716735 : checked 39 824633716735 = true := join 39 824633716735 (by decide +kernel) v1649267433470 v1649267433471
theorem v412316858367 : checked 38 412316858367 = true := join 38 412316858367 (by decide +kernel) v824633716734 v824633716735
theorem v206158429183 : checked 37 206158429183 = true := join 37 206158429183 (by decide +kernel) v412316858366 v412316858367
theorem v103079214591 : checked 36 103079214591 = true := join 36 103079214591 (by decide +kernel) v206158429182 v206158429183
theorem v51539607295 : checked 35 51539607295 = true := join 35 51539607295 (by decide +kernel) v103079214590 v103079214591
theorem v25769803647 : checked 34 25769803647 = true := join 34 25769803647 (by decide +kernel) v51539607294 v51539607295
theorem v12884901823 : checked 33 12884901823 = true := join 33 12884901823 (by decide +kernel) v25769803646 v25769803647
theorem v6442450911 : checked 32 6442450911 = true := join 32 6442450911 (by decide +kernel) v12884901822 v12884901823
theorem v3221225455 : checked 31 3221225455 = true := join 31 3221225455 (by decide +kernel) v6442450910 v6442450911
theorem v1610612727 : checked 30 1610612727 = true := join 30 1610612727 (by decide +kernel) v3221225454 v3221225455
theorem v805306363 : checked 29 805306363 = true := join 29 805306363 (by decide +kernel) v1610612726 v1610612727
theorem v402653181 : checked 28 402653181 = true := join 28 402653181 (by decide +kernel) v805306362 v805306363
theorem v201326590 : checked 27 201326590 = true := join 27 201326590 (by decide +kernel) v402653180 v402653181

end Erdos789
