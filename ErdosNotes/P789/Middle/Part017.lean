import ErdosNotes.P789.Middle.Core

set_option maxRecDepth 8192
set_option maxHeartbeats 0
namespace Erdos789.Middle

theorem v67108860 : checked 25 67108860 = true := by decide +kernel
theorem v134217722 : checked 26 134217722 = true := by decide +kernel
theorem v268435446 : checked 27 268435446 = true := by decide +kernel
theorem v536870894 : checked 28 536870894 = true := by decide +kernel
theorem v1073741790 : checked 29 1073741790 = true := by decide +kernel
theorem v2147483582 : checked 30 2147483582 = true := by decide +kernel
theorem v4294967166 : checked 31 4294967166 = true := by decide +kernel
theorem v8589934334 : checked 32 8589934334 = true := by decide +kernel
theorem v17179868670 : checked 33 17179868670 = true := by decide +kernel
theorem v34359737342 : checked 34 34359737342 = true := by decide +kernel
theorem v68719474686 : checked 35 68719474686 = true := by decide +kernel
theorem v68719474687 : checked 35 68719474687 = true := by decide +kernel
theorem v34359737343 : checked 34 34359737343 = true := join 34 34359737343 (by decide +kernel) v68719474686 v68719474687
theorem v17179868671 : checked 33 17179868671 = true := join 33 17179868671 (by decide +kernel) v34359737342 v34359737343
theorem v8589934335 : checked 32 8589934335 = true := join 32 8589934335 (by decide +kernel) v17179868670 v17179868671
theorem v4294967167 : checked 31 4294967167 = true := join 31 4294967167 (by decide +kernel) v8589934334 v8589934335
theorem v2147483583 : checked 30 2147483583 = true := join 30 2147483583 (by decide +kernel) v4294967166 v4294967167
theorem v1073741791 : checked 29 1073741791 = true := join 29 1073741791 (by decide +kernel) v2147483582 v2147483583
theorem v536870895 : checked 28 536870895 = true := join 28 536870895 (by decide +kernel) v1073741790 v1073741791
theorem v268435447 : checked 27 268435447 = true := join 27 268435447 (by decide +kernel) v536870894 v536870895
theorem v134217723 : checked 26 134217723 = true := join 26 134217723 (by decide +kernel) v268435446 v268435447
theorem v67108861 : checked 25 67108861 = true := join 25 67108861 (by decide +kernel) v134217722 v134217723
theorem v33554430 : checked 24 33554430 = true := join 24 33554430 (by decide +kernel) v67108860 v67108861
theorem v134217724 : checked 26 134217724 = true := by decide +kernel
theorem v268435450 : checked 27 268435450 = true := by decide +kernel
theorem v536870902 : checked 28 536870902 = true := by decide +kernel
theorem v1073741806 : checked 29 1073741806 = true := by decide +kernel
theorem v2147483614 : checked 30 2147483614 = true := by decide +kernel
theorem v4294967230 : checked 31 4294967230 = true := by decide +kernel
theorem v8589934462 : checked 32 8589934462 = true := by decide +kernel
theorem v17179868926 : checked 33 17179868926 = true := by decide +kernel
theorem v34359737854 : checked 34 34359737854 = true := by decide +kernel
theorem v68719475710 : checked 35 68719475710 = true := by decide +kernel
theorem v68719475711 : checked 35 68719475711 = true := by decide +kernel
theorem v34359737855 : checked 34 34359737855 = true := join 34 34359737855 (by decide +kernel) v68719475710 v68719475711
theorem v17179868927 : checked 33 17179868927 = true := join 33 17179868927 (by decide +kernel) v34359737854 v34359737855
theorem v8589934463 : checked 32 8589934463 = true := join 32 8589934463 (by decide +kernel) v17179868926 v17179868927
theorem v4294967231 : checked 31 4294967231 = true := join 31 4294967231 (by decide +kernel) v8589934462 v8589934463
theorem v2147483615 : checked 30 2147483615 = true := join 30 2147483615 (by decide +kernel) v4294967230 v4294967231
theorem v1073741807 : checked 29 1073741807 = true := join 29 1073741807 (by decide +kernel) v2147483614 v2147483615
theorem v536870903 : checked 28 536870903 = true := join 28 536870903 (by decide +kernel) v1073741806 v1073741807
theorem v268435451 : checked 27 268435451 = true := join 27 268435451 (by decide +kernel) v536870902 v536870903
theorem v134217725 : checked 26 134217725 = true := join 26 134217725 (by decide +kernel) v268435450 v268435451
theorem v67108862 : checked 25 67108862 = true := join 25 67108862 (by decide +kernel) v134217724 v134217725
theorem v268435452 : checked 27 268435452 = true := by decide +kernel
theorem v536870906 : checked 28 536870906 = true := by decide +kernel
theorem v1073741814 : checked 29 1073741814 = true := by decide +kernel
theorem v2147483630 : checked 30 2147483630 = true := by decide +kernel
theorem v4294967262 : checked 31 4294967262 = true := by decide +kernel
theorem v8589934526 : checked 32 8589934526 = true := by decide +kernel
theorem v17179869054 : checked 33 17179869054 = true := by decide +kernel
theorem v34359738110 : checked 34 34359738110 = true := by decide +kernel
theorem v34359738111 : checked 34 34359738111 = true := by decide +kernel
theorem v17179869055 : checked 33 17179869055 = true := join 33 17179869055 (by decide +kernel) v34359738110 v34359738111
theorem v8589934527 : checked 32 8589934527 = true := join 32 8589934527 (by decide +kernel) v17179869054 v17179869055
theorem v4294967263 : checked 31 4294967263 = true := join 31 4294967263 (by decide +kernel) v8589934526 v8589934527
theorem v2147483631 : checked 30 2147483631 = true := join 30 2147483631 (by decide +kernel) v4294967262 v4294967263
theorem v1073741815 : checked 29 1073741815 = true := join 29 1073741815 (by decide +kernel) v2147483630 v2147483631
theorem v536870907 : checked 28 536870907 = true := join 28 536870907 (by decide +kernel) v1073741814 v1073741815
theorem v268435453 : checked 27 268435453 = true := join 27 268435453 (by decide +kernel) v536870906 v536870907
theorem v134217726 : checked 26 134217726 = true := join 26 134217726 (by decide +kernel) v268435452 v268435453
theorem v536870908 : checked 28 536870908 = true := by decide +kernel
theorem v1073741818 : checked 29 1073741818 = true := by decide +kernel
theorem v2147483638 : checked 30 2147483638 = true := by decide +kernel
theorem v4294967278 : checked 31 4294967278 = true := by decide +kernel
theorem v8589934558 : checked 32 8589934558 = true := by decide +kernel
theorem v17179869118 : checked 33 17179869118 = true := by decide +kernel
theorem v34359738238 : checked 34 34359738238 = true := by decide +kernel
theorem v34359738239 : checked 34 34359738239 = true := by decide +kernel
theorem v17179869119 : checked 33 17179869119 = true := join 33 17179869119 (by decide +kernel) v34359738238 v34359738239
theorem v8589934559 : checked 32 8589934559 = true := join 32 8589934559 (by decide +kernel) v17179869118 v17179869119
theorem v4294967279 : checked 31 4294967279 = true := join 31 4294967279 (by decide +kernel) v8589934558 v8589934559
theorem v2147483639 : checked 30 2147483639 = true := join 30 2147483639 (by decide +kernel) v4294967278 v4294967279
theorem v1073741819 : checked 29 1073741819 = true := join 29 1073741819 (by decide +kernel) v2147483638 v2147483639
theorem v536870909 : checked 28 536870909 = true := join 28 536870909 (by decide +kernel) v1073741818 v1073741819
theorem v268435454 : checked 27 268435454 = true := join 27 268435454 (by decide +kernel) v536870908 v536870909
theorem v1073741820 : checked 29 1073741820 = true := by decide +kernel
theorem v2147483642 : checked 30 2147483642 = true := by decide +kernel
theorem v4294967286 : checked 31 4294967286 = true := by decide +kernel
theorem v8589934574 : checked 32 8589934574 = true := by decide +kernel
theorem v17179869150 : checked 33 17179869150 = true := by decide +kernel
theorem v34359738302 : checked 34 34359738302 = true := by decide +kernel
theorem v34359738303 : checked 34 34359738303 = true := by decide +kernel
theorem v17179869151 : checked 33 17179869151 = true := join 33 17179869151 (by decide +kernel) v34359738302 v34359738303
theorem v8589934575 : checked 32 8589934575 = true := join 32 8589934575 (by decide +kernel) v17179869150 v17179869151
theorem v4294967287 : checked 31 4294967287 = true := join 31 4294967287 (by decide +kernel) v8589934574 v8589934575
theorem v2147483643 : checked 30 2147483643 = true := join 30 2147483643 (by decide +kernel) v4294967286 v4294967287
theorem v1073741821 : checked 29 1073741821 = true := join 29 1073741821 (by decide +kernel) v2147483642 v2147483643
theorem v536870910 : checked 28 536870910 = true := join 28 536870910 (by decide +kernel) v1073741820 v1073741821
theorem v2147483644 : checked 30 2147483644 = true := by decide +kernel
theorem v4294967290 : checked 31 4294967290 = true := by decide +kernel
theorem v8589934582 : checked 32 8589934582 = true := by decide +kernel
theorem v17179869166 : checked 33 17179869166 = true := by decide +kernel
theorem v34359738334 : checked 34 34359738334 = true := by decide +kernel
theorem v34359738335 : checked 34 34359738335 = true := by decide +kernel
theorem v17179869167 : checked 33 17179869167 = true := join 33 17179869167 (by decide +kernel) v34359738334 v34359738335
theorem v8589934583 : checked 32 8589934583 = true := join 32 8589934583 (by decide +kernel) v17179869166 v17179869167
theorem v4294967291 : checked 31 4294967291 = true := join 31 4294967291 (by decide +kernel) v8589934582 v8589934583
theorem v2147483645 : checked 30 2147483645 = true := join 30 2147483645 (by decide +kernel) v4294967290 v4294967291
theorem v1073741822 : checked 29 1073741822 = true := join 29 1073741822 (by decide +kernel) v2147483644 v2147483645
theorem v4294967292 : checked 31 4294967292 = true := by decide +kernel
theorem v8589934586 : checked 32 8589934586 = true := by decide +kernel
theorem v17179869174 : checked 33 17179869174 = true := by decide +kernel
theorem v34359738350 : checked 34 34359738350 = true := by decide +kernel
theorem v68719476702 : checked 35 68719476702 = true := by decide +kernel
theorem v68719476703 : checked 35 68719476703 = true := by decide +kernel
theorem v34359738351 : checked 34 34359738351 = true := join 34 34359738351 (by decide +kernel) v68719476702 v68719476703
theorem v17179869175 : checked 33 17179869175 = true := join 33 17179869175 (by decide +kernel) v34359738350 v34359738351
theorem v8589934587 : checked 32 8589934587 = true := join 32 8589934587 (by decide +kernel) v17179869174 v17179869175
theorem v4294967293 : checked 31 4294967293 = true := join 31 4294967293 (by decide +kernel) v8589934586 v8589934587
theorem v2147483646 : checked 30 2147483646 = true := join 30 2147483646 (by decide +kernel) v4294967292 v4294967293
theorem v8589934588 : checked 32 8589934588 = true := by decide +kernel
theorem v17179869178 : checked 33 17179869178 = true := by decide +kernel
theorem v34359738358 : checked 34 34359738358 = true := by decide +kernel
theorem v68719476718 : checked 35 68719476718 = true := by decide +kernel
theorem v68719476719 : checked 35 68719476719 = true := by decide +kernel
theorem v34359738359 : checked 34 34359738359 = true := join 34 34359738359 (by decide +kernel) v68719476718 v68719476719
theorem v17179869179 : checked 33 17179869179 = true := join 33 17179869179 (by decide +kernel) v34359738358 v34359738359
theorem v8589934589 : checked 32 8589934589 = true := join 32 8589934589 (by decide +kernel) v17179869178 v17179869179
theorem v4294967294 : checked 31 4294967294 = true := join 31 4294967294 (by decide +kernel) v8589934588 v8589934589
theorem v17179869180 : checked 33 17179869180 = true := by decide +kernel
theorem v34359738362 : checked 34 34359738362 = true := by decide +kernel
theorem v68719476726 : checked 35 68719476726 = true := by decide +kernel
theorem v68719476727 : checked 35 68719476727 = true := by decide +kernel
theorem v34359738363 : checked 34 34359738363 = true := join 34 34359738363 (by decide +kernel) v68719476726 v68719476727
theorem v17179869181 : checked 33 17179869181 = true := join 33 17179869181 (by decide +kernel) v34359738362 v34359738363
theorem v8589934590 : checked 32 8589934590 = true := join 32 8589934590 (by decide +kernel) v17179869180 v17179869181
theorem v34359738364 : checked 34 34359738364 = true := by decide +kernel
theorem v68719476730 : checked 35 68719476730 = true := by decide +kernel
theorem v68719476731 : checked 35 68719476731 = true := by decide +kernel
theorem v34359738365 : checked 34 34359738365 = true := join 34 34359738365 (by decide +kernel) v68719476730 v68719476731
theorem v17179869182 : checked 33 17179869182 = true := join 33 17179869182 (by decide +kernel) v34359738364 v34359738365
theorem v68719476732 : checked 35 68719476732 = true := by decide +kernel
theorem v137438953466 : checked 36 137438953466 = true := by decide +kernel
theorem v137438953467 : checked 36 137438953467 = true := by decide +kernel
theorem v68719476733 : checked 35 68719476733 = true := join 35 68719476733 (by decide +kernel) v137438953466 v137438953467
theorem v34359738366 : checked 34 34359738366 = true := join 34 34359738366 (by decide +kernel) v68719476732 v68719476733
theorem v137438953468 : checked 36 137438953468 = true := by decide +kernel
theorem v137438953469 : checked 36 137438953469 = true := by decide +kernel
theorem v68719476734 : checked 35 68719476734 = true := join 35 68719476734 (by decide +kernel) v137438953468 v137438953469
theorem v137438953470 : checked 36 137438953470 = true := by decide +kernel
theorem v274877906942 : checked 37 274877906942 = true := by decide +kernel
theorem v549755813886 : checked 38 549755813886 = true := by decide +kernel
theorem v1099511627774 : checked 39 1099511627774 = true := by decide +kernel
theorem v2199023255550 : checked 40 2199023255550 = true := by decide +kernel
theorem v4398046511102 : checked 41 4398046511102 = true := by decide +kernel
theorem v4398046511103 : checked 41 4398046511103 = true := by decide +kernel
theorem v2199023255551 : checked 40 2199023255551 = true := join 40 2199023255551 (by decide +kernel) v4398046511102 v4398046511103
theorem v1099511627775 : checked 39 1099511627775 = true := join 39 1099511627775 (by decide +kernel) v2199023255550 v2199023255551
theorem v549755813887 : checked 38 549755813887 = true := join 38 549755813887 (by decide +kernel) v1099511627774 v1099511627775
theorem v274877906943 : checked 37 274877906943 = true := join 37 274877906943 (by decide +kernel) v549755813886 v549755813887
theorem v137438953471 : checked 36 137438953471 = true := join 36 137438953471 (by decide +kernel) v274877906942 v274877906943
theorem v68719476735 : checked 35 68719476735 = true := join 35 68719476735 (by decide +kernel) v137438953470 v137438953471
theorem v34359738367 : checked 34 34359738367 = true := join 34 34359738367 (by decide +kernel) v68719476734 v68719476735
theorem v17179869183 : checked 33 17179869183 = true := join 33 17179869183 (by decide +kernel) v34359738366 v34359738367
theorem v8589934591 : checked 32 8589934591 = true := join 32 8589934591 (by decide +kernel) v17179869182 v17179869183
theorem v4294967295 : checked 31 4294967295 = true := join 31 4294967295 (by decide +kernel) v8589934590 v8589934591
theorem v2147483647 : checked 30 2147483647 = true := join 30 2147483647 (by decide +kernel) v4294967294 v4294967295
theorem v1073741823 : checked 29 1073741823 = true := join 29 1073741823 (by decide +kernel) v2147483646 v2147483647
theorem v536870911 : checked 28 536870911 = true := join 28 536870911 (by decide +kernel) v1073741822 v1073741823
theorem v268435455 : checked 27 268435455 = true := join 27 268435455 (by decide +kernel) v536870910 v536870911
theorem v134217727 : checked 26 134217727 = true := join 26 134217727 (by decide +kernel) v268435454 v268435455
theorem v67108863 : checked 25 67108863 = true := join 25 67108863 (by decide +kernel) v134217726 v134217727
theorem v33554431 : checked 24 33554431 = true := join 24 33554431 (by decide +kernel) v67108862 v67108863
theorem v16777215 : checked 23 16777215 = true := join 23 16777215 (by decide +kernel) v33554430 v33554431

end Erdos789.Middle
