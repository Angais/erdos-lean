import ErdosNotes.P789.Input

set_option maxRecDepth 8192
set_option maxHeartbeats 0
namespace Erdos789

theorem v805306364 : checked 29 805306364 = true := by decide +kernel
theorem v1610612730 : checked 30 1610612730 = true := by decide +kernel
theorem v3221225462 : checked 31 3221225462 = true := by decide +kernel
theorem v6442450926 : checked 32 6442450926 = true := by decide +kernel
theorem v12884901854 : checked 33 12884901854 = true := by decide +kernel
theorem v25769803710 : checked 34 25769803710 = true := by decide +kernel
theorem v51539607422 : checked 35 51539607422 = true := by decide +kernel
theorem v103079214846 : checked 36 103079214846 = true := by decide +kernel
theorem v206158429694 : checked 37 206158429694 = true := by decide +kernel
theorem v412316859390 : checked 38 412316859390 = true := by decide +kernel
theorem v824633718782 : checked 39 824633718782 = true := by decide +kernel
theorem v1649267437566 : checked 40 1649267437566 = true := by decide +kernel
theorem v3298534875134 : checked 41 3298534875134 = true := by decide +kernel
theorem v6597069750270 : checked 42 6597069750270 = true := by decide +kernel
theorem v13194139500542 : checked 43 13194139500542 = true := by decide +kernel
theorem v26388279001086 : checked 44 26388279001086 = true := by decide +kernel
theorem v52776558002174 : checked 45 52776558002174 = true := by decide +kernel
theorem v52776558002175 : checked 45 52776558002175 = true := by decide +kernel
theorem v26388279001087 : checked 44 26388279001087 = true := join 44 26388279001087 (by decide +kernel) v52776558002174 v52776558002175
theorem v13194139500543 : checked 43 13194139500543 = true := join 43 13194139500543 (by decide +kernel) v26388279001086 v26388279001087
theorem v6597069750271 : checked 42 6597069750271 = true := join 42 6597069750271 (by decide +kernel) v13194139500542 v13194139500543
theorem v3298534875135 : checked 41 3298534875135 = true := join 41 3298534875135 (by decide +kernel) v6597069750270 v6597069750271
theorem v1649267437567 : checked 40 1649267437567 = true := join 40 1649267437567 (by decide +kernel) v3298534875134 v3298534875135
theorem v824633718783 : checked 39 824633718783 = true := join 39 824633718783 (by decide +kernel) v1649267437566 v1649267437567
theorem v412316859391 : checked 38 412316859391 = true := join 38 412316859391 (by decide +kernel) v824633718782 v824633718783
theorem v206158429695 : checked 37 206158429695 = true := join 37 206158429695 (by decide +kernel) v412316859390 v412316859391
theorem v103079214847 : checked 36 103079214847 = true := join 36 103079214847 (by decide +kernel) v206158429694 v206158429695
theorem v51539607423 : checked 35 51539607423 = true := join 35 51539607423 (by decide +kernel) v103079214846 v103079214847
theorem v25769803711 : checked 34 25769803711 = true := join 34 25769803711 (by decide +kernel) v51539607422 v51539607423
theorem v12884901855 : checked 33 12884901855 = true := join 33 12884901855 (by decide +kernel) v25769803710 v25769803711
theorem v6442450927 : checked 32 6442450927 = true := join 32 6442450927 (by decide +kernel) v12884901854 v12884901855
theorem v3221225463 : checked 31 3221225463 = true := join 31 3221225463 (by decide +kernel) v6442450926 v6442450927
theorem v1610612731 : checked 30 1610612731 = true := join 30 1610612731 (by decide +kernel) v3221225462 v3221225463
theorem v805306365 : checked 29 805306365 = true := join 29 805306365 (by decide +kernel) v1610612730 v1610612731
theorem v402653182 : checked 28 402653182 = true := join 28 402653182 (by decide +kernel) v805306364 v805306365
theorem v1610612732 : checked 30 1610612732 = true := by decide +kernel
theorem v3221225466 : checked 31 3221225466 = true := by decide +kernel
theorem v6442450934 : checked 32 6442450934 = true := by decide +kernel
theorem v12884901870 : checked 33 12884901870 = true := by decide +kernel
theorem v25769803742 : checked 34 25769803742 = true := by decide +kernel
theorem v51539607486 : checked 35 51539607486 = true := by decide +kernel
theorem v103079214974 : checked 36 103079214974 = true := by decide +kernel
theorem v206158429950 : checked 37 206158429950 = true := by decide +kernel
theorem v412316859902 : checked 38 412316859902 = true := by decide +kernel
theorem v824633719806 : checked 39 824633719806 = true := by decide +kernel
theorem v1649267439614 : checked 40 1649267439614 = true := by decide +kernel
theorem v3298534879230 : checked 41 3298534879230 = true := by decide +kernel
theorem v6597069758462 : checked 42 6597069758462 = true := by decide +kernel
theorem v13194139516926 : checked 43 13194139516926 = true := by decide +kernel
theorem v26388279033854 : checked 44 26388279033854 = true := by decide +kernel
theorem v52776558067710 : checked 45 52776558067710 = true := by decide +kernel
theorem v52776558067711 : checked 45 52776558067711 = true := by decide +kernel
theorem v26388279033855 : checked 44 26388279033855 = true := join 44 26388279033855 (by decide +kernel) v52776558067710 v52776558067711
theorem v13194139516927 : checked 43 13194139516927 = true := join 43 13194139516927 (by decide +kernel) v26388279033854 v26388279033855
theorem v6597069758463 : checked 42 6597069758463 = true := join 42 6597069758463 (by decide +kernel) v13194139516926 v13194139516927
theorem v3298534879231 : checked 41 3298534879231 = true := join 41 3298534879231 (by decide +kernel) v6597069758462 v6597069758463
theorem v1649267439615 : checked 40 1649267439615 = true := join 40 1649267439615 (by decide +kernel) v3298534879230 v3298534879231
theorem v824633719807 : checked 39 824633719807 = true := join 39 824633719807 (by decide +kernel) v1649267439614 v1649267439615
theorem v412316859903 : checked 38 412316859903 = true := join 38 412316859903 (by decide +kernel) v824633719806 v824633719807
theorem v206158429951 : checked 37 206158429951 = true := join 37 206158429951 (by decide +kernel) v412316859902 v412316859903
theorem v103079214975 : checked 36 103079214975 = true := join 36 103079214975 (by decide +kernel) v206158429950 v206158429951
theorem v51539607487 : checked 35 51539607487 = true := join 35 51539607487 (by decide +kernel) v103079214974 v103079214975
theorem v25769803743 : checked 34 25769803743 = true := join 34 25769803743 (by decide +kernel) v51539607486 v51539607487
theorem v12884901871 : checked 33 12884901871 = true := join 33 12884901871 (by decide +kernel) v25769803742 v25769803743
theorem v6442450935 : checked 32 6442450935 = true := join 32 6442450935 (by decide +kernel) v12884901870 v12884901871
theorem v3221225467 : checked 31 3221225467 = true := join 31 3221225467 (by decide +kernel) v6442450934 v6442450935
theorem v1610612733 : checked 30 1610612733 = true := join 30 1610612733 (by decide +kernel) v3221225466 v3221225467
theorem v805306366 : checked 29 805306366 = true := join 29 805306366 (by decide +kernel) v1610612732 v1610612733
theorem v3221225468 : checked 31 3221225468 = true := by decide +kernel
theorem v6442450938 : checked 32 6442450938 = true := by decide +kernel
theorem v12884901878 : checked 33 12884901878 = true := by decide +kernel
theorem v25769803758 : checked 34 25769803758 = true := by decide +kernel
theorem v51539607518 : checked 35 51539607518 = true := by decide +kernel
theorem v103079215038 : checked 36 103079215038 = true := by decide +kernel
theorem v206158430078 : checked 37 206158430078 = true := by decide +kernel
theorem v412316860158 : checked 38 412316860158 = true := by decide +kernel
theorem v824633720318 : checked 39 824633720318 = true := by decide +kernel
theorem v1649267440638 : checked 40 1649267440638 = true := by decide +kernel
theorem v3298534881278 : checked 41 3298534881278 = true := by decide +kernel
theorem v6597069762558 : checked 42 6597069762558 = true := by decide +kernel
theorem v13194139525118 : checked 43 13194139525118 = true := by decide +kernel
theorem v26388279050238 : checked 44 26388279050238 = true := by decide +kernel
theorem v52776558100478 : checked 45 52776558100478 = true := by decide +kernel
theorem v105553116200958 : checked 46 105553116200958 = true := by decide +kernel
theorem v105553116200959 : checked 46 105553116200959 = true := by decide +kernel
theorem v52776558100479 : checked 45 52776558100479 = true := join 45 52776558100479 (by decide +kernel) v105553116200958 v105553116200959
theorem v26388279050239 : checked 44 26388279050239 = true := join 44 26388279050239 (by decide +kernel) v52776558100478 v52776558100479
theorem v13194139525119 : checked 43 13194139525119 = true := join 43 13194139525119 (by decide +kernel) v26388279050238 v26388279050239
theorem v6597069762559 : checked 42 6597069762559 = true := join 42 6597069762559 (by decide +kernel) v13194139525118 v13194139525119
theorem v3298534881279 : checked 41 3298534881279 = true := join 41 3298534881279 (by decide +kernel) v6597069762558 v6597069762559
theorem v1649267440639 : checked 40 1649267440639 = true := join 40 1649267440639 (by decide +kernel) v3298534881278 v3298534881279
theorem v824633720319 : checked 39 824633720319 = true := join 39 824633720319 (by decide +kernel) v1649267440638 v1649267440639
theorem v412316860159 : checked 38 412316860159 = true := join 38 412316860159 (by decide +kernel) v824633720318 v824633720319
theorem v206158430079 : checked 37 206158430079 = true := join 37 206158430079 (by decide +kernel) v412316860158 v412316860159
theorem v103079215039 : checked 36 103079215039 = true := join 36 103079215039 (by decide +kernel) v206158430078 v206158430079
theorem v51539607519 : checked 35 51539607519 = true := join 35 51539607519 (by decide +kernel) v103079215038 v103079215039
theorem v25769803759 : checked 34 25769803759 = true := join 34 25769803759 (by decide +kernel) v51539607518 v51539607519
theorem v12884901879 : checked 33 12884901879 = true := join 33 12884901879 (by decide +kernel) v25769803758 v25769803759
theorem v6442450939 : checked 32 6442450939 = true := join 32 6442450939 (by decide +kernel) v12884901878 v12884901879
theorem v3221225469 : checked 31 3221225469 = true := join 31 3221225469 (by decide +kernel) v6442450938 v6442450939
theorem v1610612734 : checked 30 1610612734 = true := join 30 1610612734 (by decide +kernel) v3221225468 v3221225469
theorem v6442450940 : checked 32 6442450940 = true := by decide +kernel
theorem v12884901882 : checked 33 12884901882 = true := by decide +kernel
theorem v25769803766 : checked 34 25769803766 = true := by decide +kernel
theorem v51539607534 : checked 35 51539607534 = true := by decide +kernel
theorem v103079215070 : checked 36 103079215070 = true := by decide +kernel
theorem v206158430142 : checked 37 206158430142 = true := by decide +kernel
theorem v412316860286 : checked 38 412316860286 = true := by decide +kernel
theorem v824633720574 : checked 39 824633720574 = true := by decide +kernel
theorem v1649267441150 : checked 40 1649267441150 = true := by decide +kernel
theorem v3298534882302 : checked 41 3298534882302 = true := by decide +kernel
theorem v6597069764606 : checked 42 6597069764606 = true := by decide +kernel
theorem v13194139529214 : checked 43 13194139529214 = true := by decide +kernel
theorem v26388279058430 : checked 44 26388279058430 = true := by decide +kernel
theorem v52776558116862 : checked 45 52776558116862 = true := by decide +kernel
theorem v105553116233726 : checked 46 105553116233726 = true := by decide +kernel
theorem v105553116233727 : checked 46 105553116233727 = true := by decide +kernel
theorem v52776558116863 : checked 45 52776558116863 = true := join 45 52776558116863 (by decide +kernel) v105553116233726 v105553116233727
theorem v26388279058431 : checked 44 26388279058431 = true := join 44 26388279058431 (by decide +kernel) v52776558116862 v52776558116863
theorem v13194139529215 : checked 43 13194139529215 = true := join 43 13194139529215 (by decide +kernel) v26388279058430 v26388279058431
theorem v6597069764607 : checked 42 6597069764607 = true := join 42 6597069764607 (by decide +kernel) v13194139529214 v13194139529215
theorem v3298534882303 : checked 41 3298534882303 = true := join 41 3298534882303 (by decide +kernel) v6597069764606 v6597069764607
theorem v1649267441151 : checked 40 1649267441151 = true := join 40 1649267441151 (by decide +kernel) v3298534882302 v3298534882303
theorem v824633720575 : checked 39 824633720575 = true := join 39 824633720575 (by decide +kernel) v1649267441150 v1649267441151
theorem v412316860287 : checked 38 412316860287 = true := join 38 412316860287 (by decide +kernel) v824633720574 v824633720575
theorem v206158430143 : checked 37 206158430143 = true := join 37 206158430143 (by decide +kernel) v412316860286 v412316860287
theorem v103079215071 : checked 36 103079215071 = true := join 36 103079215071 (by decide +kernel) v206158430142 v206158430143
theorem v51539607535 : checked 35 51539607535 = true := join 35 51539607535 (by decide +kernel) v103079215070 v103079215071
theorem v25769803767 : checked 34 25769803767 = true := join 34 25769803767 (by decide +kernel) v51539607534 v51539607535
theorem v12884901883 : checked 33 12884901883 = true := join 33 12884901883 (by decide +kernel) v25769803766 v25769803767
theorem v6442450941 : checked 32 6442450941 = true := join 32 6442450941 (by decide +kernel) v12884901882 v12884901883
theorem v3221225470 : checked 31 3221225470 = true := join 31 3221225470 (by decide +kernel) v6442450940 v6442450941
theorem v12884901884 : checked 33 12884901884 = true := by decide +kernel
theorem v25769803770 : checked 34 25769803770 = true := by decide +kernel
theorem v51539607542 : checked 35 51539607542 = true := by decide +kernel
theorem v103079215086 : checked 36 103079215086 = true := by decide +kernel
theorem v206158430174 : checked 37 206158430174 = true := by decide +kernel
theorem v412316860350 : checked 38 412316860350 = true := by decide +kernel
theorem v824633720702 : checked 39 824633720702 = true := by decide +kernel
theorem v1649267441406 : checked 40 1649267441406 = true := by decide +kernel
theorem v3298534882814 : checked 41 3298534882814 = true := by decide +kernel
theorem v6597069765630 : checked 42 6597069765630 = true := by decide +kernel
theorem v13194139531262 : checked 43 13194139531262 = true := by decide +kernel
theorem v26388279062526 : checked 44 26388279062526 = true := by decide +kernel
theorem v52776558125054 : checked 45 52776558125054 = true := by decide +kernel
theorem v52776558125055 : checked 45 52776558125055 = true := by decide +kernel
theorem v26388279062527 : checked 44 26388279062527 = true := join 44 26388279062527 (by decide +kernel) v52776558125054 v52776558125055
theorem v13194139531263 : checked 43 13194139531263 = true := join 43 13194139531263 (by decide +kernel) v26388279062526 v26388279062527
theorem v6597069765631 : checked 42 6597069765631 = true := join 42 6597069765631 (by decide +kernel) v13194139531262 v13194139531263
theorem v3298534882815 : checked 41 3298534882815 = true := join 41 3298534882815 (by decide +kernel) v6597069765630 v6597069765631
theorem v1649267441407 : checked 40 1649267441407 = true := join 40 1649267441407 (by decide +kernel) v3298534882814 v3298534882815
theorem v824633720703 : checked 39 824633720703 = true := join 39 824633720703 (by decide +kernel) v1649267441406 v1649267441407
theorem v412316860351 : checked 38 412316860351 = true := join 38 412316860351 (by decide +kernel) v824633720702 v824633720703
theorem v206158430175 : checked 37 206158430175 = true := join 37 206158430175 (by decide +kernel) v412316860350 v412316860351
theorem v103079215087 : checked 36 103079215087 = true := join 36 103079215087 (by decide +kernel) v206158430174 v206158430175
theorem v51539607543 : checked 35 51539607543 = true := join 35 51539607543 (by decide +kernel) v103079215086 v103079215087
theorem v25769803771 : checked 34 25769803771 = true := join 34 25769803771 (by decide +kernel) v51539607542 v51539607543
theorem v12884901885 : checked 33 12884901885 = true := join 33 12884901885 (by decide +kernel) v25769803770 v25769803771
theorem v6442450942 : checked 32 6442450942 = true := join 32 6442450942 (by decide +kernel) v12884901884 v12884901885
theorem v25769803772 : checked 34 25769803772 = true := by decide +kernel
theorem v51539607546 : checked 35 51539607546 = true := by decide +kernel
theorem v103079215094 : checked 36 103079215094 = true := by decide +kernel
theorem v206158430190 : checked 37 206158430190 = true := by decide +kernel
theorem v412316860382 : checked 38 412316860382 = true := by decide +kernel
theorem v824633720766 : checked 39 824633720766 = true := by decide +kernel
theorem v1649267441534 : checked 40 1649267441534 = true := by decide +kernel
theorem v3298534883070 : checked 41 3298534883070 = true := by decide +kernel
theorem v6597069766142 : checked 42 6597069766142 = true := by decide +kernel
theorem v13194139532286 : checked 43 13194139532286 = true := by decide +kernel
theorem v26388279064574 : checked 44 26388279064574 = true := by decide +kernel
theorem v52776558129150 : checked 45 52776558129150 = true := by decide +kernel
theorem v105553116258302 : checked 46 105553116258302 = true := by decide +kernel
theorem v105553116258303 : checked 46 105553116258303 = true := by decide +kernel
theorem v52776558129151 : checked 45 52776558129151 = true := join 45 52776558129151 (by decide +kernel) v105553116258302 v105553116258303
theorem v26388279064575 : checked 44 26388279064575 = true := join 44 26388279064575 (by decide +kernel) v52776558129150 v52776558129151
theorem v13194139532287 : checked 43 13194139532287 = true := join 43 13194139532287 (by decide +kernel) v26388279064574 v26388279064575
theorem v6597069766143 : checked 42 6597069766143 = true := join 42 6597069766143 (by decide +kernel) v13194139532286 v13194139532287
theorem v3298534883071 : checked 41 3298534883071 = true := join 41 3298534883071 (by decide +kernel) v6597069766142 v6597069766143
theorem v1649267441535 : checked 40 1649267441535 = true := join 40 1649267441535 (by decide +kernel) v3298534883070 v3298534883071
theorem v824633720767 : checked 39 824633720767 = true := join 39 824633720767 (by decide +kernel) v1649267441534 v1649267441535
theorem v412316860383 : checked 38 412316860383 = true := join 38 412316860383 (by decide +kernel) v824633720766 v824633720767
theorem v206158430191 : checked 37 206158430191 = true := join 37 206158430191 (by decide +kernel) v412316860382 v412316860383
theorem v103079215095 : checked 36 103079215095 = true := join 36 103079215095 (by decide +kernel) v206158430190 v206158430191
theorem v51539607547 : checked 35 51539607547 = true := join 35 51539607547 (by decide +kernel) v103079215094 v103079215095
theorem v25769803773 : checked 34 25769803773 = true := join 34 25769803773 (by decide +kernel) v51539607546 v51539607547
theorem v12884901886 : checked 33 12884901886 = true := join 33 12884901886 (by decide +kernel) v25769803772 v25769803773

end Erdos789
