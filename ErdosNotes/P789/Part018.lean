import ErdosNotes.P789.Input

set_option maxRecDepth 8192
set_option maxHeartbeats 0
namespace Erdos789

theorem v98268 : checked 16 98268 = true := by decide +kernel
theorem v196538 : checked 17 196538 = true := by decide +kernel
theorem v393078 : checked 18 393078 = true := by decide +kernel
theorem v786158 : checked 19 786158 = true := by decide +kernel
theorem v1572318 : checked 20 1572318 = true := by decide +kernel
theorem v3144638 : checked 21 3144638 = true := by decide +kernel
theorem v6289278 : checked 22 6289278 = true := by decide +kernel
theorem v12578558 : checked 23 12578558 = true := by decide +kernel
theorem v25157118 : checked 24 25157118 = true := by decide +kernel
theorem v50314238 : checked 25 50314238 = true := by decide +kernel
theorem v100628478 : checked 26 100628478 = true := by decide +kernel
theorem v201256958 : checked 27 201256958 = true := by decide +kernel
theorem v201256959 : checked 27 201256959 = true := by decide +kernel
theorem v100628479 : checked 26 100628479 = true := join 26 100628479 (by decide +kernel) v201256958 v201256959
theorem v50314239 : checked 25 50314239 = true := join 25 50314239 (by decide +kernel) v100628478 v100628479
theorem v25157119 : checked 24 25157119 = true := join 24 25157119 (by decide +kernel) v50314238 v50314239
theorem v12578559 : checked 23 12578559 = true := join 23 12578559 (by decide +kernel) v25157118 v25157119
theorem v6289279 : checked 22 6289279 = true := join 22 6289279 (by decide +kernel) v12578558 v12578559
theorem v3144639 : checked 21 3144639 = true := join 21 3144639 (by decide +kernel) v6289278 v6289279
theorem v1572319 : checked 20 1572319 = true := join 20 1572319 (by decide +kernel) v3144638 v3144639
theorem v786159 : checked 19 786159 = true := join 19 786159 (by decide +kernel) v1572318 v1572319
theorem v393079 : checked 18 393079 = true := join 18 393079 (by decide +kernel) v786158 v786159
theorem v196539 : checked 17 196539 = true := join 17 196539 (by decide +kernel) v393078 v393079
theorem v98269 : checked 16 98269 = true := join 16 98269 (by decide +kernel) v196538 v196539
theorem v49134 : checked 15 49134 = true := join 15 49134 (by decide +kernel) v98268 v98269
theorem v196540 : checked 17 196540 = true := by decide +kernel
theorem v393082 : checked 18 393082 = true := by decide +kernel
theorem v786166 : checked 19 786166 = true := by decide +kernel
theorem v1572334 : checked 20 1572334 = true := by decide +kernel
theorem v3144670 : checked 21 3144670 = true := by decide +kernel
theorem v6289342 : checked 22 6289342 = true := by decide +kernel
theorem v12578686 : checked 23 12578686 = true := by decide +kernel
theorem v25157374 : checked 24 25157374 = true := by decide +kernel
theorem v50314750 : checked 25 50314750 = true := by decide +kernel
theorem v100629502 : checked 26 100629502 = true := by decide +kernel
theorem v201259006 : checked 27 201259006 = true := by decide +kernel
theorem v201259007 : checked 27 201259007 = true := by decide +kernel
theorem v100629503 : checked 26 100629503 = true := join 26 100629503 (by decide +kernel) v201259006 v201259007
theorem v50314751 : checked 25 50314751 = true := join 25 50314751 (by decide +kernel) v100629502 v100629503
theorem v25157375 : checked 24 25157375 = true := join 24 25157375 (by decide +kernel) v50314750 v50314751
theorem v12578687 : checked 23 12578687 = true := join 23 12578687 (by decide +kernel) v25157374 v25157375
theorem v6289343 : checked 22 6289343 = true := join 22 6289343 (by decide +kernel) v12578686 v12578687
theorem v3144671 : checked 21 3144671 = true := join 21 3144671 (by decide +kernel) v6289342 v6289343
theorem v1572335 : checked 20 1572335 = true := join 20 1572335 (by decide +kernel) v3144670 v3144671
theorem v786167 : checked 19 786167 = true := join 19 786167 (by decide +kernel) v1572334 v1572335
theorem v393083 : checked 18 393083 = true := join 18 393083 (by decide +kernel) v786166 v786167
theorem v196541 : checked 17 196541 = true := join 17 196541 (by decide +kernel) v393082 v393083
theorem v98270 : checked 16 98270 = true := join 16 98270 (by decide +kernel) v196540 v196541
theorem v393084 : checked 18 393084 = true := by decide +kernel
theorem v786170 : checked 19 786170 = true := by decide +kernel
theorem v1572342 : checked 20 1572342 = true := by decide +kernel
theorem v3144686 : checked 21 3144686 = true := by decide +kernel
theorem v6289374 : checked 22 6289374 = true := by decide +kernel
theorem v12578750 : checked 23 12578750 = true := by decide +kernel
theorem v25157502 : checked 24 25157502 = true := by decide +kernel
theorem v50315006 : checked 25 50315006 = true := by decide +kernel
theorem v100630014 : checked 26 100630014 = true := by decide +kernel
theorem v201260030 : checked 27 201260030 = true := by decide +kernel
theorem v402520062 : checked 28 402520062 = true := by decide +kernel
theorem v805040126 : checked 29 805040126 = true := by decide +kernel
theorem v805040127 : checked 29 805040127 = true := by decide +kernel
theorem v402520063 : checked 28 402520063 = true := join 28 402520063 (by decide +kernel) v805040126 v805040127
theorem v201260031 : checked 27 201260031 = true := join 27 201260031 (by decide +kernel) v402520062 v402520063
theorem v100630015 : checked 26 100630015 = true := join 26 100630015 (by decide +kernel) v201260030 v201260031
theorem v50315007 : checked 25 50315007 = true := join 25 50315007 (by decide +kernel) v100630014 v100630015
theorem v25157503 : checked 24 25157503 = true := join 24 25157503 (by decide +kernel) v50315006 v50315007
theorem v12578751 : checked 23 12578751 = true := join 23 12578751 (by decide +kernel) v25157502 v25157503
theorem v6289375 : checked 22 6289375 = true := join 22 6289375 (by decide +kernel) v12578750 v12578751
theorem v3144687 : checked 21 3144687 = true := join 21 3144687 (by decide +kernel) v6289374 v6289375
theorem v1572343 : checked 20 1572343 = true := join 20 1572343 (by decide +kernel) v3144686 v3144687
theorem v786171 : checked 19 786171 = true := join 19 786171 (by decide +kernel) v1572342 v1572343
theorem v393085 : checked 18 393085 = true := join 18 393085 (by decide +kernel) v786170 v786171
theorem v196542 : checked 17 196542 = true := join 17 196542 (by decide +kernel) v393084 v393085
theorem v786172 : checked 19 786172 = true := by decide +kernel
theorem v1572346 : checked 20 1572346 = true := by decide +kernel
theorem v3144694 : checked 21 3144694 = true := by decide +kernel
theorem v6289390 : checked 22 6289390 = true := by decide +kernel
theorem v12578782 : checked 23 12578782 = true := by decide +kernel
theorem v25157566 : checked 24 25157566 = true := by decide +kernel
theorem v50315134 : checked 25 50315134 = true := by decide +kernel
theorem v50315135 : checked 25 50315135 = true := by decide +kernel
theorem v25157567 : checked 24 25157567 = true := join 24 25157567 (by decide +kernel) v50315134 v50315135
theorem v12578783 : checked 23 12578783 = true := join 23 12578783 (by decide +kernel) v25157566 v25157567
theorem v6289391 : checked 22 6289391 = true := join 22 6289391 (by decide +kernel) v12578782 v12578783
theorem v3144695 : checked 21 3144695 = true := join 21 3144695 (by decide +kernel) v6289390 v6289391
theorem v1572347 : checked 20 1572347 = true := join 20 1572347 (by decide +kernel) v3144694 v3144695
theorem v786173 : checked 19 786173 = true := join 19 786173 (by decide +kernel) v1572346 v1572347
theorem v393086 : checked 18 393086 = true := join 18 393086 (by decide +kernel) v786172 v786173
theorem v1572348 : checked 20 1572348 = true := by decide +kernel
theorem v3144698 : checked 21 3144698 = true := by decide +kernel
theorem v6289398 : checked 22 6289398 = true := by decide +kernel
theorem v12578798 : checked 23 12578798 = true := by decide +kernel
theorem v25157598 : checked 24 25157598 = true := by decide +kernel
theorem v50315198 : checked 25 50315198 = true := by decide +kernel
theorem v100630398 : checked 26 100630398 = true := by decide +kernel
theorem v201260798 : checked 27 201260798 = true := by decide +kernel
theorem v402521598 : checked 28 402521598 = true := by decide +kernel
theorem v402521599 : checked 28 402521599 = true := by decide +kernel
theorem v201260799 : checked 27 201260799 = true := join 27 201260799 (by decide +kernel) v402521598 v402521599
theorem v100630399 : checked 26 100630399 = true := join 26 100630399 (by decide +kernel) v201260798 v201260799
theorem v50315199 : checked 25 50315199 = true := join 25 50315199 (by decide +kernel) v100630398 v100630399
theorem v25157599 : checked 24 25157599 = true := join 24 25157599 (by decide +kernel) v50315198 v50315199
theorem v12578799 : checked 23 12578799 = true := join 23 12578799 (by decide +kernel) v25157598 v25157599
theorem v6289399 : checked 22 6289399 = true := join 22 6289399 (by decide +kernel) v12578798 v12578799
theorem v3144699 : checked 21 3144699 = true := join 21 3144699 (by decide +kernel) v6289398 v6289399
theorem v1572349 : checked 20 1572349 = true := join 20 1572349 (by decide +kernel) v3144698 v3144699
theorem v786174 : checked 19 786174 = true := join 19 786174 (by decide +kernel) v1572348 v1572349
theorem v3144700 : checked 21 3144700 = true := by decide +kernel
theorem v6289402 : checked 22 6289402 = true := by decide +kernel
theorem v12578806 : checked 23 12578806 = true := by decide +kernel
theorem v25157614 : checked 24 25157614 = true := by decide +kernel
theorem v50315230 : checked 25 50315230 = true := by decide +kernel
theorem v50315231 : checked 25 50315231 = true := by decide +kernel
theorem v25157615 : checked 24 25157615 = true := join 24 25157615 (by decide +kernel) v50315230 v50315231
theorem v12578807 : checked 23 12578807 = true := join 23 12578807 (by decide +kernel) v25157614 v25157615
theorem v6289403 : checked 22 6289403 = true := join 22 6289403 (by decide +kernel) v12578806 v12578807
theorem v3144701 : checked 21 3144701 = true := join 21 3144701 (by decide +kernel) v6289402 v6289403
theorem v1572350 : checked 20 1572350 = true := join 20 1572350 (by decide +kernel) v3144700 v3144701
theorem v6289404 : checked 22 6289404 = true := by decide +kernel
theorem v12578810 : checked 23 12578810 = true := by decide +kernel
theorem v25157622 : checked 24 25157622 = true := by decide +kernel
theorem v50315246 : checked 25 50315246 = true := by decide +kernel
theorem v100630494 : checked 26 100630494 = true := by decide +kernel
theorem v201260990 : checked 27 201260990 = true := by decide +kernel
theorem v402521982 : checked 28 402521982 = true := by decide +kernel
theorem v805043966 : checked 29 805043966 = true := by decide +kernel
theorem v1610087934 : checked 30 1610087934 = true := by decide +kernel
theorem v3220175870 : checked 31 3220175870 = true := by decide +kernel
theorem v3220175871 : checked 31 3220175871 = true := by decide +kernel
theorem v1610087935 : checked 30 1610087935 = true := join 30 1610087935 (by decide +kernel) v3220175870 v3220175871
theorem v805043967 : checked 29 805043967 = true := join 29 805043967 (by decide +kernel) v1610087934 v1610087935
theorem v402521983 : checked 28 402521983 = true := join 28 402521983 (by decide +kernel) v805043966 v805043967
theorem v201260991 : checked 27 201260991 = true := join 27 201260991 (by decide +kernel) v402521982 v402521983
theorem v100630495 : checked 26 100630495 = true := join 26 100630495 (by decide +kernel) v201260990 v201260991
theorem v50315247 : checked 25 50315247 = true := join 25 50315247 (by decide +kernel) v100630494 v100630495
theorem v25157623 : checked 24 25157623 = true := join 24 25157623 (by decide +kernel) v50315246 v50315247
theorem v12578811 : checked 23 12578811 = true := join 23 12578811 (by decide +kernel) v25157622 v25157623
theorem v6289405 : checked 22 6289405 = true := join 22 6289405 (by decide +kernel) v12578810 v12578811
theorem v3144702 : checked 21 3144702 = true := join 21 3144702 (by decide +kernel) v6289404 v6289405
theorem v12578812 : checked 23 12578812 = true := by decide +kernel
theorem v25157626 : checked 24 25157626 = true := by decide +kernel
theorem v50315254 : checked 25 50315254 = true := by decide +kernel
theorem v100630510 : checked 26 100630510 = true := by decide +kernel
theorem v201261022 : checked 27 201261022 = true := by decide +kernel
theorem v402522046 : checked 28 402522046 = true := by decide +kernel
theorem v805044094 : checked 29 805044094 = true := by decide +kernel
theorem v1610088190 : checked 30 1610088190 = true := by decide +kernel
theorem v3220176382 : checked 31 3220176382 = true := by decide +kernel
theorem v6440352766 : checked 32 6440352766 = true := by decide +kernel
theorem v12880705534 : checked 33 12880705534 = true := by decide +kernel
theorem v25761411070 : checked 34 25761411070 = true := by decide +kernel
theorem v25761411071 : checked 34 25761411071 = true := by decide +kernel
theorem v12880705535 : checked 33 12880705535 = true := join 33 12880705535 (by decide +kernel) v25761411070 v25761411071
theorem v6440352767 : checked 32 6440352767 = true := join 32 6440352767 (by decide +kernel) v12880705534 v12880705535
theorem v3220176383 : checked 31 3220176383 = true := join 31 3220176383 (by decide +kernel) v6440352766 v6440352767
theorem v1610088191 : checked 30 1610088191 = true := join 30 1610088191 (by decide +kernel) v3220176382 v3220176383
theorem v805044095 : checked 29 805044095 = true := join 29 805044095 (by decide +kernel) v1610088190 v1610088191
theorem v402522047 : checked 28 402522047 = true := join 28 402522047 (by decide +kernel) v805044094 v805044095
theorem v201261023 : checked 27 201261023 = true := join 27 201261023 (by decide +kernel) v402522046 v402522047
theorem v100630511 : checked 26 100630511 = true := join 26 100630511 (by decide +kernel) v201261022 v201261023
theorem v50315255 : checked 25 50315255 = true := join 25 50315255 (by decide +kernel) v100630510 v100630511
theorem v25157627 : checked 24 25157627 = true := join 24 25157627 (by decide +kernel) v50315254 v50315255
theorem v12578813 : checked 23 12578813 = true := join 23 12578813 (by decide +kernel) v25157626 v25157627
theorem v6289406 : checked 22 6289406 = true := join 22 6289406 (by decide +kernel) v12578812 v12578813
theorem v25157628 : checked 24 25157628 = true := by decide +kernel
theorem v50315258 : checked 25 50315258 = true := by decide +kernel
theorem v100630518 : checked 26 100630518 = true := by decide +kernel
theorem v201261038 : checked 27 201261038 = true := by decide +kernel
theorem v402522078 : checked 28 402522078 = true := by decide +kernel
theorem v805044158 : checked 29 805044158 = true := by decide +kernel
theorem v805044159 : checked 29 805044159 = true := by decide +kernel
theorem v402522079 : checked 28 402522079 = true := join 28 402522079 (by decide +kernel) v805044158 v805044159
theorem v201261039 : checked 27 201261039 = true := join 27 201261039 (by decide +kernel) v402522078 v402522079
theorem v100630519 : checked 26 100630519 = true := join 26 100630519 (by decide +kernel) v201261038 v201261039
theorem v50315259 : checked 25 50315259 = true := join 25 50315259 (by decide +kernel) v100630518 v100630519
theorem v25157629 : checked 24 25157629 = true := join 24 25157629 (by decide +kernel) v50315258 v50315259
theorem v12578814 : checked 23 12578814 = true := join 23 12578814 (by decide +kernel) v25157628 v25157629
theorem v50315260 : checked 25 50315260 = true := by decide +kernel
theorem v100630522 : checked 26 100630522 = true := by decide +kernel
theorem v201261046 : checked 27 201261046 = true := by decide +kernel
theorem v201261047 : checked 27 201261047 = true := by decide +kernel
theorem v100630523 : checked 26 100630523 = true := join 26 100630523 (by decide +kernel) v201261046 v201261047
theorem v50315261 : checked 25 50315261 = true := join 25 50315261 (by decide +kernel) v100630522 v100630523
theorem v25157630 : checked 24 25157630 = true := join 24 25157630 (by decide +kernel) v50315260 v50315261
theorem v100630524 : checked 26 100630524 = true := by decide +kernel
theorem v201261050 : checked 27 201261050 = true := by decide +kernel
theorem v402522102 : checked 28 402522102 = true := by decide +kernel
theorem v805044206 : checked 29 805044206 = true := by decide +kernel
theorem v805044207 : checked 29 805044207 = true := by decide +kernel
theorem v402522103 : checked 28 402522103 = true := join 28 402522103 (by decide +kernel) v805044206 v805044207
theorem v201261051 : checked 27 201261051 = true := join 27 201261051 (by decide +kernel) v402522102 v402522103
theorem v100630525 : checked 26 100630525 = true := join 26 100630525 (by decide +kernel) v201261050 v201261051
theorem v50315262 : checked 25 50315262 = true := join 25 50315262 (by decide +kernel) v100630524 v100630525
theorem v201261052 : checked 27 201261052 = true := by decide +kernel
theorem v201261053 : checked 27 201261053 = true := by decide +kernel
theorem v100630526 : checked 26 100630526 = true := join 26 100630526 (by decide +kernel) v201261052 v201261053
theorem v402522108 : checked 28 402522108 = true := by decide +kernel
theorem v805044218 : checked 29 805044218 = true := by decide +kernel
theorem v1610088438 : checked 30 1610088438 = true := by decide +kernel
theorem v3220176878 : checked 31 3220176878 = true := by decide +kernel
theorem v6440353758 : checked 32 6440353758 = true := by decide +kernel
theorem v6440353759 : checked 32 6440353759 = true := by decide +kernel
theorem v3220176879 : checked 31 3220176879 = true := join 31 3220176879 (by decide +kernel) v6440353758 v6440353759
theorem v1610088439 : checked 30 1610088439 = true := join 30 1610088439 (by decide +kernel) v3220176878 v3220176879
theorem v805044219 : checked 29 805044219 = true := join 29 805044219 (by decide +kernel) v1610088438 v1610088439
theorem v402522109 : checked 28 402522109 = true := join 28 402522109 (by decide +kernel) v805044218 v805044219
theorem v201261054 : checked 27 201261054 = true := join 27 201261054 (by decide +kernel) v402522108 v402522109
theorem v402522110 : checked 28 402522110 = true := by decide +kernel
theorem v805044222 : checked 29 805044222 = true := by decide +kernel
theorem v1610088446 : checked 30 1610088446 = true := by decide +kernel
theorem v3220176894 : checked 31 3220176894 = true := by decide +kernel
theorem v6440353790 : checked 32 6440353790 = true := by decide +kernel
theorem v12880707582 : checked 33 12880707582 = true := by decide +kernel
theorem v25761415166 : checked 34 25761415166 = true := by decide +kernel
theorem v51522830334 : checked 35 51522830334 = true := by decide +kernel
theorem v103045660670 : checked 36 103045660670 = true := by decide +kernel
theorem v206091321342 : checked 37 206091321342 = true := by decide +kernel
theorem v412182642686 : checked 38 412182642686 = true := by decide +kernel
theorem v824365285374 : checked 39 824365285374 = true := by decide +kernel
theorem v1648730570750 : checked 40 1648730570750 = true := by decide +kernel
theorem v3297461141502 : checked 41 3297461141502 = true := by decide +kernel
theorem v6594922283006 : checked 42 6594922283006 = true := by decide +kernel
theorem v13189844566014 : checked 43 13189844566014 = true := by decide +kernel
theorem v26379689132030 : checked 44 26379689132030 = true := by decide +kernel
theorem v52759378264062 : checked 45 52759378264062 = true := by decide +kernel
theorem v105518756528126 : checked 46 105518756528126 = true := by decide +kernel
theorem v211037513056254 : checked 47 211037513056254 = true := by decide +kernel
theorem v211037513056255 : checked 47 211037513056255 = true := by decide +kernel
theorem v105518756528127 : checked 46 105518756528127 = true := join 46 105518756528127 (by decide +kernel) v211037513056254 v211037513056255
theorem v52759378264063 : checked 45 52759378264063 = true := join 45 52759378264063 (by decide +kernel) v105518756528126 v105518756528127
theorem v26379689132031 : checked 44 26379689132031 = true := join 44 26379689132031 (by decide +kernel) v52759378264062 v52759378264063
theorem v13189844566015 : checked 43 13189844566015 = true := join 43 13189844566015 (by decide +kernel) v26379689132030 v26379689132031
theorem v6594922283007 : checked 42 6594922283007 = true := join 42 6594922283007 (by decide +kernel) v13189844566014 v13189844566015
theorem v3297461141503 : checked 41 3297461141503 = true := join 41 3297461141503 (by decide +kernel) v6594922283006 v6594922283007
theorem v1648730570751 : checked 40 1648730570751 = true := join 40 1648730570751 (by decide +kernel) v3297461141502 v3297461141503
theorem v824365285375 : checked 39 824365285375 = true := join 39 824365285375 (by decide +kernel) v1648730570750 v1648730570751
theorem v412182642687 : checked 38 412182642687 = true := join 38 412182642687 (by decide +kernel) v824365285374 v824365285375
theorem v206091321343 : checked 37 206091321343 = true := join 37 206091321343 (by decide +kernel) v412182642686 v412182642687
theorem v103045660671 : checked 36 103045660671 = true := join 36 103045660671 (by decide +kernel) v206091321342 v206091321343
theorem v51522830335 : checked 35 51522830335 = true := join 35 51522830335 (by decide +kernel) v103045660670 v103045660671
theorem v25761415167 : checked 34 25761415167 = true := join 34 25761415167 (by decide +kernel) v51522830334 v51522830335
theorem v12880707583 : checked 33 12880707583 = true := join 33 12880707583 (by decide +kernel) v25761415166 v25761415167
theorem v6440353791 : checked 32 6440353791 = true := join 32 6440353791 (by decide +kernel) v12880707582 v12880707583
theorem v3220176895 : checked 31 3220176895 = true := join 31 3220176895 (by decide +kernel) v6440353790 v6440353791
theorem v1610088447 : checked 30 1610088447 = true := join 30 1610088447 (by decide +kernel) v3220176894 v3220176895
theorem v805044223 : checked 29 805044223 = true := join 29 805044223 (by decide +kernel) v1610088446 v1610088447
theorem v402522111 : checked 28 402522111 = true := join 28 402522111 (by decide +kernel) v805044222 v805044223
theorem v201261055 : checked 27 201261055 = true := join 27 201261055 (by decide +kernel) v402522110 v402522111
theorem v100630527 : checked 26 100630527 = true := join 26 100630527 (by decide +kernel) v201261054 v201261055
theorem v50315263 : checked 25 50315263 = true := join 25 50315263 (by decide +kernel) v100630526 v100630527
theorem v25157631 : checked 24 25157631 = true := join 24 25157631 (by decide +kernel) v50315262 v50315263
theorem v12578815 : checked 23 12578815 = true := join 23 12578815 (by decide +kernel) v25157630 v25157631
theorem v6289407 : checked 22 6289407 = true := join 22 6289407 (by decide +kernel) v12578814 v12578815
theorem v3144703 : checked 21 3144703 = true := join 21 3144703 (by decide +kernel) v6289406 v6289407
theorem v1572351 : checked 20 1572351 = true := join 20 1572351 (by decide +kernel) v3144702 v3144703
theorem v786175 : checked 19 786175 = true := join 19 786175 (by decide +kernel) v1572350 v1572351
theorem v393087 : checked 18 393087 = true := join 18 393087 (by decide +kernel) v786174 v786175
theorem v196543 : checked 17 196543 = true := join 17 196543 (by decide +kernel) v393086 v393087
theorem v98271 : checked 16 98271 = true := join 16 98271 (by decide +kernel) v196542 v196543
theorem v49135 : checked 15 49135 = true := join 15 49135 (by decide +kernel) v98270 v98271
theorem v24567 : checked 14 24567 = true := join 14 24567 (by decide +kernel) v49134 v49135

end Erdos789
