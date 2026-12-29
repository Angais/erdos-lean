import ErdosNotes.P789.Input

set_option maxRecDepth 8192
set_option maxHeartbeats 0
namespace Erdos789

theorem v4194292 : checked 21 4194292 = true := by decide +kernel
theorem v8388586 : checked 22 8388586 = true := by decide +kernel
theorem v16777174 : checked 23 16777174 = true := by decide +kernel
theorem v33554350 : checked 24 33554350 = true := by decide +kernel
theorem v67108702 : checked 25 67108702 = true := by decide +kernel
theorem v134217406 : checked 26 134217406 = true := by decide +kernel
theorem v268434814 : checked 27 268434814 = true := by decide +kernel
theorem v536869630 : checked 28 536869630 = true := by decide +kernel
theorem v1073739262 : checked 29 1073739262 = true := by decide +kernel
theorem v2147478526 : checked 30 2147478526 = true := by decide +kernel
theorem v4294957054 : checked 31 4294957054 = true := by decide +kernel
theorem v8589914110 : checked 32 8589914110 = true := by decide +kernel
theorem v17179828222 : checked 33 17179828222 = true := by decide +kernel
theorem v34359656446 : checked 34 34359656446 = true := by decide +kernel
theorem v68719312894 : checked 35 68719312894 = true := by decide +kernel
theorem v137438625790 : checked 36 137438625790 = true := by decide +kernel
theorem v274877251582 : checked 37 274877251582 = true := by decide +kernel
theorem v549754503166 : checked 38 549754503166 = true := by decide +kernel
theorem v549754503167 : checked 38 549754503167 = true := by decide +kernel
theorem v274877251583 : checked 37 274877251583 = true := join 37 274877251583 (by decide +kernel) v549754503166 v549754503167
theorem v137438625791 : checked 36 137438625791 = true := join 36 137438625791 (by decide +kernel) v274877251582 v274877251583
theorem v68719312895 : checked 35 68719312895 = true := join 35 68719312895 (by decide +kernel) v137438625790 v137438625791
theorem v34359656447 : checked 34 34359656447 = true := join 34 34359656447 (by decide +kernel) v68719312894 v68719312895
theorem v17179828223 : checked 33 17179828223 = true := join 33 17179828223 (by decide +kernel) v34359656446 v34359656447
theorem v8589914111 : checked 32 8589914111 = true := join 32 8589914111 (by decide +kernel) v17179828222 v17179828223
theorem v4294957055 : checked 31 4294957055 = true := join 31 4294957055 (by decide +kernel) v8589914110 v8589914111
theorem v2147478527 : checked 30 2147478527 = true := join 30 2147478527 (by decide +kernel) v4294957054 v4294957055
theorem v1073739263 : checked 29 1073739263 = true := join 29 1073739263 (by decide +kernel) v2147478526 v2147478527
theorem v536869631 : checked 28 536869631 = true := join 28 536869631 (by decide +kernel) v1073739262 v1073739263
theorem v268434815 : checked 27 268434815 = true := join 27 268434815 (by decide +kernel) v536869630 v536869631
theorem v134217407 : checked 26 134217407 = true := join 26 134217407 (by decide +kernel) v268434814 v268434815
theorem v67108703 : checked 25 67108703 = true := join 25 67108703 (by decide +kernel) v134217406 v134217407
theorem v33554351 : checked 24 33554351 = true := join 24 33554351 (by decide +kernel) v67108702 v67108703
theorem v16777175 : checked 23 16777175 = true := join 23 16777175 (by decide +kernel) v33554350 v33554351
theorem v8388587 : checked 22 8388587 = true := join 22 8388587 (by decide +kernel) v16777174 v16777175
theorem v4194293 : checked 21 4194293 = true := join 21 4194293 (by decide +kernel) v8388586 v8388587
theorem v2097146 : checked 20 2097146 = true := join 20 2097146 (by decide +kernel) v4194292 v4194293
theorem v8388588 : checked 22 8388588 = true := by decide +kernel
theorem v16777178 : checked 23 16777178 = true := by decide +kernel
theorem v33554358 : checked 24 33554358 = true := by decide +kernel
theorem v67108718 : checked 25 67108718 = true := by decide +kernel
theorem v134217438 : checked 26 134217438 = true := by decide +kernel
theorem v268434878 : checked 27 268434878 = true := by decide +kernel
theorem v536869758 : checked 28 536869758 = true := by decide +kernel
theorem v1073739518 : checked 29 1073739518 = true := by decide +kernel
theorem v2147479038 : checked 30 2147479038 = true := by decide +kernel
theorem v4294958078 : checked 31 4294958078 = true := by decide +kernel
theorem v8589916158 : checked 32 8589916158 = true := by decide +kernel
theorem v17179832318 : checked 33 17179832318 = true := by decide +kernel
theorem v34359664638 : checked 34 34359664638 = true := by decide +kernel
theorem v68719329278 : checked 35 68719329278 = true := by decide +kernel
theorem v137438658558 : checked 36 137438658558 = true := by decide +kernel
theorem v274877317118 : checked 37 274877317118 = true := by decide +kernel
theorem v549754634238 : checked 38 549754634238 = true := by decide +kernel
theorem v1099509268478 : checked 39 1099509268478 = true := by decide +kernel
theorem v2199018536958 : checked 40 2199018536958 = true := by decide +kernel
theorem v4398037073918 : checked 41 4398037073918 = true := by decide +kernel
theorem v4398037073919 : checked 41 4398037073919 = true := by decide +kernel
theorem v2199018536959 : checked 40 2199018536959 = true := join 40 2199018536959 (by decide +kernel) v4398037073918 v4398037073919
theorem v1099509268479 : checked 39 1099509268479 = true := join 39 1099509268479 (by decide +kernel) v2199018536958 v2199018536959
theorem v549754634239 : checked 38 549754634239 = true := join 38 549754634239 (by decide +kernel) v1099509268478 v1099509268479
theorem v274877317119 : checked 37 274877317119 = true := join 37 274877317119 (by decide +kernel) v549754634238 v549754634239
theorem v137438658559 : checked 36 137438658559 = true := join 36 137438658559 (by decide +kernel) v274877317118 v274877317119
theorem v68719329279 : checked 35 68719329279 = true := join 35 68719329279 (by decide +kernel) v137438658558 v137438658559
theorem v34359664639 : checked 34 34359664639 = true := join 34 34359664639 (by decide +kernel) v68719329278 v68719329279
theorem v17179832319 : checked 33 17179832319 = true := join 33 17179832319 (by decide +kernel) v34359664638 v34359664639
theorem v8589916159 : checked 32 8589916159 = true := join 32 8589916159 (by decide +kernel) v17179832318 v17179832319
theorem v4294958079 : checked 31 4294958079 = true := join 31 4294958079 (by decide +kernel) v8589916158 v8589916159
theorem v2147479039 : checked 30 2147479039 = true := join 30 2147479039 (by decide +kernel) v4294958078 v4294958079
theorem v1073739519 : checked 29 1073739519 = true := join 29 1073739519 (by decide +kernel) v2147479038 v2147479039
theorem v536869759 : checked 28 536869759 = true := join 28 536869759 (by decide +kernel) v1073739518 v1073739519
theorem v268434879 : checked 27 268434879 = true := join 27 268434879 (by decide +kernel) v536869758 v536869759
theorem v134217439 : checked 26 134217439 = true := join 26 134217439 (by decide +kernel) v268434878 v268434879
theorem v67108719 : checked 25 67108719 = true := join 25 67108719 (by decide +kernel) v134217438 v134217439
theorem v33554359 : checked 24 33554359 = true := join 24 33554359 (by decide +kernel) v67108718 v67108719
theorem v16777179 : checked 23 16777179 = true := join 23 16777179 (by decide +kernel) v33554358 v33554359
theorem v8388589 : checked 22 8388589 = true := join 22 8388589 (by decide +kernel) v16777178 v16777179
theorem v4194294 : checked 21 4194294 = true := join 21 4194294 (by decide +kernel) v8388588 v8388589
theorem v16777180 : checked 23 16777180 = true := by decide +kernel
theorem v33554362 : checked 24 33554362 = true := by decide +kernel
theorem v67108726 : checked 25 67108726 = true := by decide +kernel
theorem v134217454 : checked 26 134217454 = true := by decide +kernel
theorem v268434910 : checked 27 268434910 = true := by decide +kernel
theorem v536869822 : checked 28 536869822 = true := by decide +kernel
theorem v1073739646 : checked 29 1073739646 = true := by decide +kernel
theorem v2147479294 : checked 30 2147479294 = true := by decide +kernel
theorem v4294958590 : checked 31 4294958590 = true := by decide +kernel
theorem v8589917182 : checked 32 8589917182 = true := by decide +kernel
theorem v17179834366 : checked 33 17179834366 = true := by decide +kernel
theorem v34359668734 : checked 34 34359668734 = true := by decide +kernel
theorem v68719337470 : checked 35 68719337470 = true := by decide +kernel
theorem v137438674942 : checked 36 137438674942 = true := by decide +kernel
theorem v274877349886 : checked 37 274877349886 = true := by decide +kernel
theorem v549754699774 : checked 38 549754699774 = true := by decide +kernel
theorem v1099509399550 : checked 39 1099509399550 = true := by decide +kernel
theorem v2199018799102 : checked 40 2199018799102 = true := by decide +kernel
theorem v2199018799103 : checked 40 2199018799103 = true := by decide +kernel
theorem v1099509399551 : checked 39 1099509399551 = true := join 39 1099509399551 (by decide +kernel) v2199018799102 v2199018799103
theorem v549754699775 : checked 38 549754699775 = true := join 38 549754699775 (by decide +kernel) v1099509399550 v1099509399551
theorem v274877349887 : checked 37 274877349887 = true := join 37 274877349887 (by decide +kernel) v549754699774 v549754699775
theorem v137438674943 : checked 36 137438674943 = true := join 36 137438674943 (by decide +kernel) v274877349886 v274877349887
theorem v68719337471 : checked 35 68719337471 = true := join 35 68719337471 (by decide +kernel) v137438674942 v137438674943
theorem v34359668735 : checked 34 34359668735 = true := join 34 34359668735 (by decide +kernel) v68719337470 v68719337471
theorem v17179834367 : checked 33 17179834367 = true := join 33 17179834367 (by decide +kernel) v34359668734 v34359668735
theorem v8589917183 : checked 32 8589917183 = true := join 32 8589917183 (by decide +kernel) v17179834366 v17179834367
theorem v4294958591 : checked 31 4294958591 = true := join 31 4294958591 (by decide +kernel) v8589917182 v8589917183
theorem v2147479295 : checked 30 2147479295 = true := join 30 2147479295 (by decide +kernel) v4294958590 v4294958591
theorem v1073739647 : checked 29 1073739647 = true := join 29 1073739647 (by decide +kernel) v2147479294 v2147479295
theorem v536869823 : checked 28 536869823 = true := join 28 536869823 (by decide +kernel) v1073739646 v1073739647
theorem v268434911 : checked 27 268434911 = true := join 27 268434911 (by decide +kernel) v536869822 v536869823
theorem v134217455 : checked 26 134217455 = true := join 26 134217455 (by decide +kernel) v268434910 v268434911
theorem v67108727 : checked 25 67108727 = true := join 25 67108727 (by decide +kernel) v134217454 v134217455
theorem v33554363 : checked 24 33554363 = true := join 24 33554363 (by decide +kernel) v67108726 v67108727
theorem v16777181 : checked 23 16777181 = true := join 23 16777181 (by decide +kernel) v33554362 v33554363
theorem v8388590 : checked 22 8388590 = true := join 22 8388590 (by decide +kernel) v16777180 v16777181
theorem v33554364 : checked 24 33554364 = true := by decide +kernel
theorem v67108730 : checked 25 67108730 = true := by decide +kernel
theorem v134217462 : checked 26 134217462 = true := by decide +kernel
theorem v268434926 : checked 27 268434926 = true := by decide +kernel
theorem v536869854 : checked 28 536869854 = true := by decide +kernel
theorem v1073739710 : checked 29 1073739710 = true := by decide +kernel
theorem v2147479422 : checked 30 2147479422 = true := by decide +kernel
theorem v4294958846 : checked 31 4294958846 = true := by decide +kernel
theorem v8589917694 : checked 32 8589917694 = true := by decide +kernel
theorem v17179835390 : checked 33 17179835390 = true := by decide +kernel
theorem v34359670782 : checked 34 34359670782 = true := by decide +kernel
theorem v68719341566 : checked 35 68719341566 = true := by decide +kernel
theorem v137438683134 : checked 36 137438683134 = true := by decide +kernel
theorem v274877366270 : checked 37 274877366270 = true := by decide +kernel
theorem v549754732542 : checked 38 549754732542 = true := by decide +kernel
theorem v1099509465086 : checked 39 1099509465086 = true := by decide +kernel
theorem v2199018930174 : checked 40 2199018930174 = true := by decide +kernel
theorem v2199018930175 : checked 40 2199018930175 = true := by decide +kernel
theorem v1099509465087 : checked 39 1099509465087 = true := join 39 1099509465087 (by decide +kernel) v2199018930174 v2199018930175
theorem v549754732543 : checked 38 549754732543 = true := join 38 549754732543 (by decide +kernel) v1099509465086 v1099509465087
theorem v274877366271 : checked 37 274877366271 = true := join 37 274877366271 (by decide +kernel) v549754732542 v549754732543
theorem v137438683135 : checked 36 137438683135 = true := join 36 137438683135 (by decide +kernel) v274877366270 v274877366271
theorem v68719341567 : checked 35 68719341567 = true := join 35 68719341567 (by decide +kernel) v137438683134 v137438683135
theorem v34359670783 : checked 34 34359670783 = true := join 34 34359670783 (by decide +kernel) v68719341566 v68719341567
theorem v17179835391 : checked 33 17179835391 = true := join 33 17179835391 (by decide +kernel) v34359670782 v34359670783
theorem v8589917695 : checked 32 8589917695 = true := join 32 8589917695 (by decide +kernel) v17179835390 v17179835391
theorem v4294958847 : checked 31 4294958847 = true := join 31 4294958847 (by decide +kernel) v8589917694 v8589917695
theorem v2147479423 : checked 30 2147479423 = true := join 30 2147479423 (by decide +kernel) v4294958846 v4294958847
theorem v1073739711 : checked 29 1073739711 = true := join 29 1073739711 (by decide +kernel) v2147479422 v2147479423
theorem v536869855 : checked 28 536869855 = true := join 28 536869855 (by decide +kernel) v1073739710 v1073739711
theorem v268434927 : checked 27 268434927 = true := join 27 268434927 (by decide +kernel) v536869854 v536869855
theorem v134217463 : checked 26 134217463 = true := join 26 134217463 (by decide +kernel) v268434926 v268434927
theorem v67108731 : checked 25 67108731 = true := join 25 67108731 (by decide +kernel) v134217462 v134217463
theorem v33554365 : checked 24 33554365 = true := join 24 33554365 (by decide +kernel) v67108730 v67108731
theorem v16777182 : checked 23 16777182 = true := join 23 16777182 (by decide +kernel) v33554364 v33554365
theorem v67108732 : checked 25 67108732 = true := by decide +kernel
theorem v134217466 : checked 26 134217466 = true := by decide +kernel
theorem v268434934 : checked 27 268434934 = true := by decide +kernel
theorem v536869870 : checked 28 536869870 = true := by decide +kernel
theorem v1073739742 : checked 29 1073739742 = true := by decide +kernel
theorem v2147479486 : checked 30 2147479486 = true := by decide +kernel
theorem v4294958974 : checked 31 4294958974 = true := by decide +kernel
theorem v8589917950 : checked 32 8589917950 = true := by decide +kernel
theorem v17179835902 : checked 33 17179835902 = true := by decide +kernel
theorem v34359671806 : checked 34 34359671806 = true := by decide +kernel
theorem v68719343614 : checked 35 68719343614 = true := by decide +kernel
theorem v137438687230 : checked 36 137438687230 = true := by decide +kernel
theorem v274877374462 : checked 37 274877374462 = true := by decide +kernel
theorem v549754748926 : checked 38 549754748926 = true := by decide +kernel
theorem v549754748927 : checked 38 549754748927 = true := by decide +kernel
theorem v274877374463 : checked 37 274877374463 = true := join 37 274877374463 (by decide +kernel) v549754748926 v549754748927
theorem v137438687231 : checked 36 137438687231 = true := join 36 137438687231 (by decide +kernel) v274877374462 v274877374463
theorem v68719343615 : checked 35 68719343615 = true := join 35 68719343615 (by decide +kernel) v137438687230 v137438687231
theorem v34359671807 : checked 34 34359671807 = true := join 34 34359671807 (by decide +kernel) v68719343614 v68719343615
theorem v17179835903 : checked 33 17179835903 = true := join 33 17179835903 (by decide +kernel) v34359671806 v34359671807
theorem v8589917951 : checked 32 8589917951 = true := join 32 8589917951 (by decide +kernel) v17179835902 v17179835903
theorem v4294958975 : checked 31 4294958975 = true := join 31 4294958975 (by decide +kernel) v8589917950 v8589917951
theorem v2147479487 : checked 30 2147479487 = true := join 30 2147479487 (by decide +kernel) v4294958974 v4294958975
theorem v1073739743 : checked 29 1073739743 = true := join 29 1073739743 (by decide +kernel) v2147479486 v2147479487
theorem v536869871 : checked 28 536869871 = true := join 28 536869871 (by decide +kernel) v1073739742 v1073739743
theorem v268434935 : checked 27 268434935 = true := join 27 268434935 (by decide +kernel) v536869870 v536869871
theorem v134217467 : checked 26 134217467 = true := join 26 134217467 (by decide +kernel) v268434934 v268434935
theorem v67108733 : checked 25 67108733 = true := join 25 67108733 (by decide +kernel) v134217466 v134217467
theorem v33554366 : checked 24 33554366 = true := join 24 33554366 (by decide +kernel) v67108732 v67108733
theorem v134217468 : checked 26 134217468 = true := by decide +kernel
theorem v268434938 : checked 27 268434938 = true := by decide +kernel
theorem v536869878 : checked 28 536869878 = true := by decide +kernel
theorem v1073739758 : checked 29 1073739758 = true := by decide +kernel
theorem v2147479518 : checked 30 2147479518 = true := by decide +kernel
theorem v4294959038 : checked 31 4294959038 = true := by decide +kernel
theorem v8589918078 : checked 32 8589918078 = true := by decide +kernel
theorem v17179836158 : checked 33 17179836158 = true := by decide +kernel
theorem v34359672318 : checked 34 34359672318 = true := by decide +kernel
theorem v68719344638 : checked 35 68719344638 = true := by decide +kernel
theorem v137438689278 : checked 36 137438689278 = true := by decide +kernel
theorem v274877378558 : checked 37 274877378558 = true := by decide +kernel
theorem v549754757118 : checked 38 549754757118 = true := by decide +kernel
theorem v1099509514238 : checked 39 1099509514238 = true := by decide +kernel
theorem v2199019028478 : checked 40 2199019028478 = true := by decide +kernel
theorem v2199019028479 : checked 40 2199019028479 = true := by decide +kernel
theorem v1099509514239 : checked 39 1099509514239 = true := join 39 1099509514239 (by decide +kernel) v2199019028478 v2199019028479
theorem v549754757119 : checked 38 549754757119 = true := join 38 549754757119 (by decide +kernel) v1099509514238 v1099509514239
theorem v274877378559 : checked 37 274877378559 = true := join 37 274877378559 (by decide +kernel) v549754757118 v549754757119
theorem v137438689279 : checked 36 137438689279 = true := join 36 137438689279 (by decide +kernel) v274877378558 v274877378559
theorem v68719344639 : checked 35 68719344639 = true := join 35 68719344639 (by decide +kernel) v137438689278 v137438689279
theorem v34359672319 : checked 34 34359672319 = true := join 34 34359672319 (by decide +kernel) v68719344638 v68719344639
theorem v17179836159 : checked 33 17179836159 = true := join 33 17179836159 (by decide +kernel) v34359672318 v34359672319
theorem v8589918079 : checked 32 8589918079 = true := join 32 8589918079 (by decide +kernel) v17179836158 v17179836159
theorem v4294959039 : checked 31 4294959039 = true := join 31 4294959039 (by decide +kernel) v8589918078 v8589918079
theorem v2147479519 : checked 30 2147479519 = true := join 30 2147479519 (by decide +kernel) v4294959038 v4294959039
theorem v1073739759 : checked 29 1073739759 = true := join 29 1073739759 (by decide +kernel) v2147479518 v2147479519
theorem v536869879 : checked 28 536869879 = true := join 28 536869879 (by decide +kernel) v1073739758 v1073739759
theorem v268434939 : checked 27 268434939 = true := join 27 268434939 (by decide +kernel) v536869878 v536869879
theorem v134217469 : checked 26 134217469 = true := join 26 134217469 (by decide +kernel) v268434938 v268434939
theorem v67108734 : checked 25 67108734 = true := join 25 67108734 (by decide +kernel) v134217468 v134217469
theorem v268434940 : checked 27 268434940 = true := by decide +kernel
theorem v536869882 : checked 28 536869882 = true := by decide +kernel
theorem v1073739766 : checked 29 1073739766 = true := by decide +kernel
theorem v2147479534 : checked 30 2147479534 = true := by decide +kernel
theorem v4294959070 : checked 31 4294959070 = true := by decide +kernel
theorem v8589918142 : checked 32 8589918142 = true := by decide +kernel
theorem v17179836286 : checked 33 17179836286 = true := by decide +kernel
theorem v34359672574 : checked 34 34359672574 = true := by decide +kernel
theorem v68719345150 : checked 35 68719345150 = true := by decide +kernel
theorem v137438690302 : checked 36 137438690302 = true := by decide +kernel
theorem v274877380606 : checked 37 274877380606 = true := by decide +kernel
theorem v549754761214 : checked 38 549754761214 = true := by decide +kernel
theorem v1099509522430 : checked 39 1099509522430 = true := by decide +kernel
theorem v1099509522431 : checked 39 1099509522431 = true := by decide +kernel
theorem v549754761215 : checked 38 549754761215 = true := join 38 549754761215 (by decide +kernel) v1099509522430 v1099509522431
theorem v274877380607 : checked 37 274877380607 = true := join 37 274877380607 (by decide +kernel) v549754761214 v549754761215
theorem v137438690303 : checked 36 137438690303 = true := join 36 137438690303 (by decide +kernel) v274877380606 v274877380607
theorem v68719345151 : checked 35 68719345151 = true := join 35 68719345151 (by decide +kernel) v137438690302 v137438690303
theorem v34359672575 : checked 34 34359672575 = true := join 34 34359672575 (by decide +kernel) v68719345150 v68719345151
theorem v17179836287 : checked 33 17179836287 = true := join 33 17179836287 (by decide +kernel) v34359672574 v34359672575
theorem v8589918143 : checked 32 8589918143 = true := join 32 8589918143 (by decide +kernel) v17179836286 v17179836287
theorem v4294959071 : checked 31 4294959071 = true := join 31 4294959071 (by decide +kernel) v8589918142 v8589918143
theorem v2147479535 : checked 30 2147479535 = true := join 30 2147479535 (by decide +kernel) v4294959070 v4294959071
theorem v1073739767 : checked 29 1073739767 = true := join 29 1073739767 (by decide +kernel) v2147479534 v2147479535
theorem v536869883 : checked 28 536869883 = true := join 28 536869883 (by decide +kernel) v1073739766 v1073739767
theorem v268434941 : checked 27 268434941 = true := join 27 268434941 (by decide +kernel) v536869882 v536869883
theorem v134217470 : checked 26 134217470 = true := join 26 134217470 (by decide +kernel) v268434940 v268434941
theorem v536869884 : checked 28 536869884 = true := by decide +kernel
theorem v1073739770 : checked 29 1073739770 = true := by decide +kernel
theorem v2147479542 : checked 30 2147479542 = true := by decide +kernel
theorem v4294959086 : checked 31 4294959086 = true := by decide +kernel
theorem v8589918174 : checked 32 8589918174 = true := by decide +kernel
theorem v17179836350 : checked 33 17179836350 = true := by decide +kernel
theorem v34359672702 : checked 34 34359672702 = true := by decide +kernel
theorem v68719345406 : checked 35 68719345406 = true := by decide +kernel
theorem v137438690814 : checked 36 137438690814 = true := by decide +kernel
theorem v274877381630 : checked 37 274877381630 = true := by decide +kernel
theorem v549754763262 : checked 38 549754763262 = true := by decide +kernel
theorem v1099509526526 : checked 39 1099509526526 = true := by decide +kernel
theorem v1099509526527 : checked 39 1099509526527 = true := by decide +kernel
theorem v549754763263 : checked 38 549754763263 = true := join 38 549754763263 (by decide +kernel) v1099509526526 v1099509526527
theorem v274877381631 : checked 37 274877381631 = true := join 37 274877381631 (by decide +kernel) v549754763262 v549754763263
theorem v137438690815 : checked 36 137438690815 = true := join 36 137438690815 (by decide +kernel) v274877381630 v274877381631
theorem v68719345407 : checked 35 68719345407 = true := join 35 68719345407 (by decide +kernel) v137438690814 v137438690815
theorem v34359672703 : checked 34 34359672703 = true := join 34 34359672703 (by decide +kernel) v68719345406 v68719345407
theorem v17179836351 : checked 33 17179836351 = true := join 33 17179836351 (by decide +kernel) v34359672702 v34359672703
theorem v8589918175 : checked 32 8589918175 = true := join 32 8589918175 (by decide +kernel) v17179836350 v17179836351
theorem v4294959087 : checked 31 4294959087 = true := join 31 4294959087 (by decide +kernel) v8589918174 v8589918175
theorem v2147479543 : checked 30 2147479543 = true := join 30 2147479543 (by decide +kernel) v4294959086 v4294959087
theorem v1073739771 : checked 29 1073739771 = true := join 29 1073739771 (by decide +kernel) v2147479542 v2147479543
theorem v536869885 : checked 28 536869885 = true := join 28 536869885 (by decide +kernel) v1073739770 v1073739771
theorem v268434942 : checked 27 268434942 = true := join 27 268434942 (by decide +kernel) v536869884 v536869885

end Erdos789
