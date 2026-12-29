import ErdosNotes.P789.Input

set_option maxRecDepth 8192
set_option maxHeartbeats 0
namespace Erdos789

theorem v196600 : checked 17 196600 = true := by decide +kernel
theorem v393202 : checked 18 393202 = true := by decide +kernel
theorem v786406 : checked 19 786406 = true := by decide +kernel
theorem v1572814 : checked 20 1572814 = true := by decide +kernel
theorem v3145630 : checked 21 3145630 = true := by decide +kernel
theorem v6291262 : checked 22 6291262 = true := by decide +kernel
theorem v12582526 : checked 23 12582526 = true := by decide +kernel
theorem v25165054 : checked 24 25165054 = true := by decide +kernel
theorem v50330110 : checked 25 50330110 = true := by decide +kernel
theorem v50330111 : checked 25 50330111 = true := by decide +kernel
theorem v25165055 : checked 24 25165055 = true := join 24 25165055 (by decide +kernel) v50330110 v50330111
theorem v12582527 : checked 23 12582527 = true := join 23 12582527 (by decide +kernel) v25165054 v25165055
theorem v6291263 : checked 22 6291263 = true := join 22 6291263 (by decide +kernel) v12582526 v12582527
theorem v3145631 : checked 21 3145631 = true := join 21 3145631 (by decide +kernel) v6291262 v6291263
theorem v1572815 : checked 20 1572815 = true := join 20 1572815 (by decide +kernel) v3145630 v3145631
theorem v786407 : checked 19 786407 = true := join 19 786407 (by decide +kernel) v1572814 v1572815
theorem v393203 : checked 18 393203 = true := join 18 393203 (by decide +kernel) v786406 v786407
theorem v196601 : checked 17 196601 = true := join 17 196601 (by decide +kernel) v393202 v393203
theorem v98300 : checked 16 98300 = true := join 16 98300 (by decide +kernel) v196600 v196601
theorem v393204 : checked 18 393204 = true := by decide +kernel
theorem v786410 : checked 19 786410 = true := by decide +kernel
theorem v1572822 : checked 20 1572822 = true := by decide +kernel
theorem v3145646 : checked 21 3145646 = true := by decide +kernel
theorem v6291294 : checked 22 6291294 = true := by decide +kernel
theorem v12582590 : checked 23 12582590 = true := by decide +kernel
theorem v25165182 : checked 24 25165182 = true := by decide +kernel
theorem v25165183 : checked 24 25165183 = true := by decide +kernel
theorem v12582591 : checked 23 12582591 = true := join 23 12582591 (by decide +kernel) v25165182 v25165183
theorem v6291295 : checked 22 6291295 = true := join 22 6291295 (by decide +kernel) v12582590 v12582591
theorem v3145647 : checked 21 3145647 = true := join 21 3145647 (by decide +kernel) v6291294 v6291295
theorem v1572823 : checked 20 1572823 = true := join 20 1572823 (by decide +kernel) v3145646 v3145647
theorem v786411 : checked 19 786411 = true := join 19 786411 (by decide +kernel) v1572822 v1572823
theorem v393205 : checked 18 393205 = true := join 18 393205 (by decide +kernel) v786410 v786411
theorem v196602 : checked 17 196602 = true := join 17 196602 (by decide +kernel) v393204 v393205
theorem v786412 : checked 19 786412 = true := by decide +kernel
theorem v1572826 : checked 20 1572826 = true := by decide +kernel
theorem v3145654 : checked 21 3145654 = true := by decide +kernel
theorem v6291310 : checked 22 6291310 = true := by decide +kernel
theorem v12582622 : checked 23 12582622 = true := by decide +kernel
theorem v25165246 : checked 24 25165246 = true := by decide +kernel
theorem v25165247 : checked 24 25165247 = true := by decide +kernel
theorem v12582623 : checked 23 12582623 = true := join 23 12582623 (by decide +kernel) v25165246 v25165247
theorem v6291311 : checked 22 6291311 = true := join 22 6291311 (by decide +kernel) v12582622 v12582623
theorem v3145655 : checked 21 3145655 = true := join 21 3145655 (by decide +kernel) v6291310 v6291311
theorem v1572827 : checked 20 1572827 = true := join 20 1572827 (by decide +kernel) v3145654 v3145655
theorem v786413 : checked 19 786413 = true := join 19 786413 (by decide +kernel) v1572826 v1572827
theorem v393206 : checked 18 393206 = true := join 18 393206 (by decide +kernel) v786412 v786413
theorem v1572828 : checked 20 1572828 = true := by decide +kernel
theorem v3145658 : checked 21 3145658 = true := by decide +kernel
theorem v6291318 : checked 22 6291318 = true := by decide +kernel
theorem v12582638 : checked 23 12582638 = true := by decide +kernel
theorem v25165278 : checked 24 25165278 = true := by decide +kernel
theorem v50330558 : checked 25 50330558 = true := by decide +kernel
theorem v100661118 : checked 26 100661118 = true := by decide +kernel
theorem v100661119 : checked 26 100661119 = true := by decide +kernel
theorem v50330559 : checked 25 50330559 = true := join 25 50330559 (by decide +kernel) v100661118 v100661119
theorem v25165279 : checked 24 25165279 = true := join 24 25165279 (by decide +kernel) v50330558 v50330559
theorem v12582639 : checked 23 12582639 = true := join 23 12582639 (by decide +kernel) v25165278 v25165279
theorem v6291319 : checked 22 6291319 = true := join 22 6291319 (by decide +kernel) v12582638 v12582639
theorem v3145659 : checked 21 3145659 = true := join 21 3145659 (by decide +kernel) v6291318 v6291319
theorem v1572829 : checked 20 1572829 = true := join 20 1572829 (by decide +kernel) v3145658 v3145659
theorem v786414 : checked 19 786414 = true := join 19 786414 (by decide +kernel) v1572828 v1572829
theorem v3145660 : checked 21 3145660 = true := by decide +kernel
theorem v6291322 : checked 22 6291322 = true := by decide +kernel
theorem v12582646 : checked 23 12582646 = true := by decide +kernel
theorem v25165294 : checked 24 25165294 = true := by decide +kernel
theorem v50330590 : checked 25 50330590 = true := by decide +kernel
theorem v100661182 : checked 26 100661182 = true := by decide +kernel
theorem v201322366 : checked 27 201322366 = true := by decide +kernel
theorem v201322367 : checked 27 201322367 = true := by decide +kernel
theorem v100661183 : checked 26 100661183 = true := join 26 100661183 (by decide +kernel) v201322366 v201322367
theorem v50330591 : checked 25 50330591 = true := join 25 50330591 (by decide +kernel) v100661182 v100661183
theorem v25165295 : checked 24 25165295 = true := join 24 25165295 (by decide +kernel) v50330590 v50330591
theorem v12582647 : checked 23 12582647 = true := join 23 12582647 (by decide +kernel) v25165294 v25165295
theorem v6291323 : checked 22 6291323 = true := join 22 6291323 (by decide +kernel) v12582646 v12582647
theorem v3145661 : checked 21 3145661 = true := join 21 3145661 (by decide +kernel) v6291322 v6291323
theorem v1572830 : checked 20 1572830 = true := join 20 1572830 (by decide +kernel) v3145660 v3145661
theorem v6291324 : checked 22 6291324 = true := by decide +kernel
theorem v6291325 : checked 22 6291325 = true := by decide +kernel
theorem v3145662 : checked 21 3145662 = true := join 21 3145662 (by decide +kernel) v6291324 v6291325
theorem v12582652 : checked 23 12582652 = true := by decide +kernel
theorem v25165306 : checked 24 25165306 = true := by decide +kernel
theorem v50330614 : checked 25 50330614 = true := by decide +kernel
theorem v50330615 : checked 25 50330615 = true := by decide +kernel
theorem v25165307 : checked 24 25165307 = true := join 24 25165307 (by decide +kernel) v50330614 v50330615
theorem v12582653 : checked 23 12582653 = true := join 23 12582653 (by decide +kernel) v25165306 v25165307
theorem v6291326 : checked 22 6291326 = true := join 22 6291326 (by decide +kernel) v12582652 v12582653
theorem v25165308 : checked 24 25165308 = true := by decide +kernel
theorem v50330618 : checked 25 50330618 = true := by decide +kernel
theorem v100661238 : checked 26 100661238 = true := by decide +kernel
theorem v201322478 : checked 27 201322478 = true := by decide +kernel
theorem v402644958 : checked 28 402644958 = true := by decide +kernel
theorem v805289918 : checked 29 805289918 = true := by decide +kernel
theorem v805289919 : checked 29 805289919 = true := by decide +kernel
theorem v402644959 : checked 28 402644959 = true := join 28 402644959 (by decide +kernel) v805289918 v805289919
theorem v201322479 : checked 27 201322479 = true := join 27 201322479 (by decide +kernel) v402644958 v402644959
theorem v100661239 : checked 26 100661239 = true := join 26 100661239 (by decide +kernel) v201322478 v201322479
theorem v50330619 : checked 25 50330619 = true := join 25 50330619 (by decide +kernel) v100661238 v100661239
theorem v25165309 : checked 24 25165309 = true := join 24 25165309 (by decide +kernel) v50330618 v50330619
theorem v12582654 : checked 23 12582654 = true := join 23 12582654 (by decide +kernel) v25165308 v25165309
theorem v50330620 : checked 25 50330620 = true := by decide +kernel
theorem v50330621 : checked 25 50330621 = true := by decide +kernel
theorem v25165310 : checked 24 25165310 = true := join 24 25165310 (by decide +kernel) v50330620 v50330621
theorem v100661244 : checked 26 100661244 = true := by decide +kernel
theorem v100661245 : checked 26 100661245 = true := by decide +kernel
theorem v50330622 : checked 25 50330622 = true := join 25 50330622 (by decide +kernel) v100661244 v100661245
theorem v100661246 : checked 26 100661246 = true := by decide +kernel
theorem v201322494 : checked 27 201322494 = true := by decide +kernel
theorem v402644990 : checked 28 402644990 = true := by decide +kernel
theorem v805289982 : checked 29 805289982 = true := by decide +kernel
theorem v1610579966 : checked 30 1610579966 = true := by decide +kernel
theorem v3221159934 : checked 31 3221159934 = true := by decide +kernel
theorem v6442319870 : checked 32 6442319870 = true := by decide +kernel
theorem v12884639742 : checked 33 12884639742 = true := by decide +kernel
theorem v25769279486 : checked 34 25769279486 = true := by decide +kernel
theorem v51538558974 : checked 35 51538558974 = true := by decide +kernel
theorem v103077117950 : checked 36 103077117950 = true := by decide +kernel
theorem v206154235902 : checked 37 206154235902 = true := by decide +kernel
theorem v412308471806 : checked 38 412308471806 = true := by decide +kernel
theorem v824616943614 : checked 39 824616943614 = true := by decide +kernel
theorem v1649233887230 : checked 40 1649233887230 = true := by decide +kernel
theorem v3298467774462 : checked 41 3298467774462 = true := by decide +kernel
theorem v6596935548926 : checked 42 6596935548926 = true := by decide +kernel
theorem v13193871097854 : checked 43 13193871097854 = true := by decide +kernel
theorem v26387742195710 : checked 44 26387742195710 = true := by decide +kernel
theorem v52775484391422 : checked 45 52775484391422 = true := by decide +kernel
theorem v105550968782846 : checked 46 105550968782846 = true := by decide +kernel
theorem v105550968782847 : checked 46 105550968782847 = true := by decide +kernel
theorem v52775484391423 : checked 45 52775484391423 = true := join 45 52775484391423 (by decide +kernel) v105550968782846 v105550968782847
theorem v26387742195711 : checked 44 26387742195711 = true := join 44 26387742195711 (by decide +kernel) v52775484391422 v52775484391423
theorem v13193871097855 : checked 43 13193871097855 = true := join 43 13193871097855 (by decide +kernel) v26387742195710 v26387742195711
theorem v6596935548927 : checked 42 6596935548927 = true := join 42 6596935548927 (by decide +kernel) v13193871097854 v13193871097855
theorem v3298467774463 : checked 41 3298467774463 = true := join 41 3298467774463 (by decide +kernel) v6596935548926 v6596935548927
theorem v1649233887231 : checked 40 1649233887231 = true := join 40 1649233887231 (by decide +kernel) v3298467774462 v3298467774463
theorem v824616943615 : checked 39 824616943615 = true := join 39 824616943615 (by decide +kernel) v1649233887230 v1649233887231
theorem v412308471807 : checked 38 412308471807 = true := join 38 412308471807 (by decide +kernel) v824616943614 v824616943615
theorem v206154235903 : checked 37 206154235903 = true := join 37 206154235903 (by decide +kernel) v412308471806 v412308471807
theorem v103077117951 : checked 36 103077117951 = true := join 36 103077117951 (by decide +kernel) v206154235902 v206154235903
theorem v51538558975 : checked 35 51538558975 = true := join 35 51538558975 (by decide +kernel) v103077117950 v103077117951
theorem v25769279487 : checked 34 25769279487 = true := join 34 25769279487 (by decide +kernel) v51538558974 v51538558975
theorem v12884639743 : checked 33 12884639743 = true := join 33 12884639743 (by decide +kernel) v25769279486 v25769279487
theorem v6442319871 : checked 32 6442319871 = true := join 32 6442319871 (by decide +kernel) v12884639742 v12884639743
theorem v3221159935 : checked 31 3221159935 = true := join 31 3221159935 (by decide +kernel) v6442319870 v6442319871
theorem v1610579967 : checked 30 1610579967 = true := join 30 1610579967 (by decide +kernel) v3221159934 v3221159935
theorem v805289983 : checked 29 805289983 = true := join 29 805289983 (by decide +kernel) v1610579966 v1610579967
theorem v402644991 : checked 28 402644991 = true := join 28 402644991 (by decide +kernel) v805289982 v805289983
theorem v201322495 : checked 27 201322495 = true := join 27 201322495 (by decide +kernel) v402644990 v402644991
theorem v100661247 : checked 26 100661247 = true := join 26 100661247 (by decide +kernel) v201322494 v201322495
theorem v50330623 : checked 25 50330623 = true := join 25 50330623 (by decide +kernel) v100661246 v100661247
theorem v25165311 : checked 24 25165311 = true := join 24 25165311 (by decide +kernel) v50330622 v50330623
theorem v12582655 : checked 23 12582655 = true := join 23 12582655 (by decide +kernel) v25165310 v25165311
theorem v6291327 : checked 22 6291327 = true := join 22 6291327 (by decide +kernel) v12582654 v12582655
theorem v3145663 : checked 21 3145663 = true := join 21 3145663 (by decide +kernel) v6291326 v6291327
theorem v1572831 : checked 20 1572831 = true := join 20 1572831 (by decide +kernel) v3145662 v3145663
theorem v786415 : checked 19 786415 = true := join 19 786415 (by decide +kernel) v1572830 v1572831
theorem v393207 : checked 18 393207 = true := join 18 393207 (by decide +kernel) v786414 v786415
theorem v196603 : checked 17 196603 = true := join 17 196603 (by decide +kernel) v393206 v393207
theorem v98301 : checked 16 98301 = true := join 16 98301 (by decide +kernel) v196602 v196603
theorem v49150 : checked 15 49150 = true := join 15 49150 (by decide +kernel) v98300 v98301

end Erdos789
