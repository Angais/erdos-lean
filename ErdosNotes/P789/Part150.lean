import ErdosNotes.P789.Input

set_option maxRecDepth 8192
set_option maxHeartbeats 0
namespace Erdos789

theorem v268435420 : checked 27 268435420 = true := by decide +kernel
theorem v536870842 : checked 28 536870842 = true := by decide +kernel
theorem v1073741686 : checked 29 1073741686 = true := by decide +kernel
theorem v2147483374 : checked 30 2147483374 = true := by decide +kernel
theorem v4294966750 : checked 31 4294966750 = true := by decide +kernel
theorem v8589933502 : checked 32 8589933502 = true := by decide +kernel
theorem v17179867006 : checked 33 17179867006 = true := by decide +kernel
theorem v34359734014 : checked 34 34359734014 = true := by decide +kernel
theorem v68719468030 : checked 35 68719468030 = true := by decide +kernel
theorem v137438936062 : checked 36 137438936062 = true := by decide +kernel
theorem v274877872126 : checked 37 274877872126 = true := by decide +kernel
theorem v549755744254 : checked 38 549755744254 = true := by decide +kernel
theorem v1099511488510 : checked 39 1099511488510 = true := by decide +kernel
theorem v1099511488511 : checked 39 1099511488511 = true := by decide +kernel
theorem v549755744255 : checked 38 549755744255 = true := join 38 549755744255 (by decide +kernel) v1099511488510 v1099511488511
theorem v274877872127 : checked 37 274877872127 = true := join 37 274877872127 (by decide +kernel) v549755744254 v549755744255
theorem v137438936063 : checked 36 137438936063 = true := join 36 137438936063 (by decide +kernel) v274877872126 v274877872127
theorem v68719468031 : checked 35 68719468031 = true := join 35 68719468031 (by decide +kernel) v137438936062 v137438936063
theorem v34359734015 : checked 34 34359734015 = true := join 34 34359734015 (by decide +kernel) v68719468030 v68719468031
theorem v17179867007 : checked 33 17179867007 = true := join 33 17179867007 (by decide +kernel) v34359734014 v34359734015
theorem v8589933503 : checked 32 8589933503 = true := join 32 8589933503 (by decide +kernel) v17179867006 v17179867007
theorem v4294966751 : checked 31 4294966751 = true := join 31 4294966751 (by decide +kernel) v8589933502 v8589933503
theorem v2147483375 : checked 30 2147483375 = true := join 30 2147483375 (by decide +kernel) v4294966750 v4294966751
theorem v1073741687 : checked 29 1073741687 = true := join 29 1073741687 (by decide +kernel) v2147483374 v2147483375
theorem v536870843 : checked 28 536870843 = true := join 28 536870843 (by decide +kernel) v1073741686 v1073741687
theorem v268435421 : checked 27 268435421 = true := join 27 268435421 (by decide +kernel) v536870842 v536870843
theorem v134217710 : checked 26 134217710 = true := join 26 134217710 (by decide +kernel) v268435420 v268435421
theorem v536870844 : checked 28 536870844 = true := by decide +kernel
theorem v1073741690 : checked 29 1073741690 = true := by decide +kernel
theorem v2147483382 : checked 30 2147483382 = true := by decide +kernel
theorem v4294966766 : checked 31 4294966766 = true := by decide +kernel
theorem v8589933534 : checked 32 8589933534 = true := by decide +kernel
theorem v17179867070 : checked 33 17179867070 = true := by decide +kernel
theorem v34359734142 : checked 34 34359734142 = true := by decide +kernel
theorem v68719468286 : checked 35 68719468286 = true := by decide +kernel
theorem v137438936574 : checked 36 137438936574 = true := by decide +kernel
theorem v274877873150 : checked 37 274877873150 = true := by decide +kernel
theorem v549755746302 : checked 38 549755746302 = true := by decide +kernel
theorem v1099511492606 : checked 39 1099511492606 = true := by decide +kernel
theorem v2199022985214 : checked 40 2199022985214 = true := by decide +kernel
theorem v4398045970430 : checked 41 4398045970430 = true := by decide +kernel
theorem v4398045970431 : checked 41 4398045970431 = true := by decide +kernel
theorem v2199022985215 : checked 40 2199022985215 = true := join 40 2199022985215 (by decide +kernel) v4398045970430 v4398045970431
theorem v1099511492607 : checked 39 1099511492607 = true := join 39 1099511492607 (by decide +kernel) v2199022985214 v2199022985215
theorem v549755746303 : checked 38 549755746303 = true := join 38 549755746303 (by decide +kernel) v1099511492606 v1099511492607
theorem v274877873151 : checked 37 274877873151 = true := join 37 274877873151 (by decide +kernel) v549755746302 v549755746303
theorem v137438936575 : checked 36 137438936575 = true := join 36 137438936575 (by decide +kernel) v274877873150 v274877873151
theorem v68719468287 : checked 35 68719468287 = true := join 35 68719468287 (by decide +kernel) v137438936574 v137438936575
theorem v34359734143 : checked 34 34359734143 = true := join 34 34359734143 (by decide +kernel) v68719468286 v68719468287
theorem v17179867071 : checked 33 17179867071 = true := join 33 17179867071 (by decide +kernel) v34359734142 v34359734143
theorem v8589933535 : checked 32 8589933535 = true := join 32 8589933535 (by decide +kernel) v17179867070 v17179867071
theorem v4294966767 : checked 31 4294966767 = true := join 31 4294966767 (by decide +kernel) v8589933534 v8589933535
theorem v2147483383 : checked 30 2147483383 = true := join 30 2147483383 (by decide +kernel) v4294966766 v4294966767
theorem v1073741691 : checked 29 1073741691 = true := join 29 1073741691 (by decide +kernel) v2147483382 v2147483383
theorem v536870845 : checked 28 536870845 = true := join 28 536870845 (by decide +kernel) v1073741690 v1073741691
theorem v268435422 : checked 27 268435422 = true := join 27 268435422 (by decide +kernel) v536870844 v536870845
theorem v1073741692 : checked 29 1073741692 = true := by decide +kernel
theorem v2147483386 : checked 30 2147483386 = true := by decide +kernel
theorem v4294966774 : checked 31 4294966774 = true := by decide +kernel
theorem v8589933550 : checked 32 8589933550 = true := by decide +kernel
theorem v17179867102 : checked 33 17179867102 = true := by decide +kernel
theorem v34359734206 : checked 34 34359734206 = true := by decide +kernel
theorem v68719468414 : checked 35 68719468414 = true := by decide +kernel
theorem v137438936830 : checked 36 137438936830 = true := by decide +kernel
theorem v274877873662 : checked 37 274877873662 = true := by decide +kernel
theorem v549755747326 : checked 38 549755747326 = true := by decide +kernel
theorem v1099511494654 : checked 39 1099511494654 = true := by decide +kernel
theorem v2199022989310 : checked 40 2199022989310 = true := by decide +kernel
theorem v2199022989311 : checked 40 2199022989311 = true := by decide +kernel
theorem v1099511494655 : checked 39 1099511494655 = true := join 39 1099511494655 (by decide +kernel) v2199022989310 v2199022989311
theorem v549755747327 : checked 38 549755747327 = true := join 38 549755747327 (by decide +kernel) v1099511494654 v1099511494655
theorem v274877873663 : checked 37 274877873663 = true := join 37 274877873663 (by decide +kernel) v549755747326 v549755747327
theorem v137438936831 : checked 36 137438936831 = true := join 36 137438936831 (by decide +kernel) v274877873662 v274877873663
theorem v68719468415 : checked 35 68719468415 = true := join 35 68719468415 (by decide +kernel) v137438936830 v137438936831
theorem v34359734207 : checked 34 34359734207 = true := join 34 34359734207 (by decide +kernel) v68719468414 v68719468415
theorem v17179867103 : checked 33 17179867103 = true := join 33 17179867103 (by decide +kernel) v34359734206 v34359734207
theorem v8589933551 : checked 32 8589933551 = true := join 32 8589933551 (by decide +kernel) v17179867102 v17179867103
theorem v4294966775 : checked 31 4294966775 = true := join 31 4294966775 (by decide +kernel) v8589933550 v8589933551
theorem v2147483387 : checked 30 2147483387 = true := join 30 2147483387 (by decide +kernel) v4294966774 v4294966775
theorem v1073741693 : checked 29 1073741693 = true := join 29 1073741693 (by decide +kernel) v2147483386 v2147483387
theorem v536870846 : checked 28 536870846 = true := join 28 536870846 (by decide +kernel) v1073741692 v1073741693
theorem v2147483388 : checked 30 2147483388 = true := by decide +kernel
theorem v4294966778 : checked 31 4294966778 = true := by decide +kernel
theorem v8589933558 : checked 32 8589933558 = true := by decide +kernel
theorem v17179867118 : checked 33 17179867118 = true := by decide +kernel
theorem v34359734238 : checked 34 34359734238 = true := by decide +kernel
theorem v68719468478 : checked 35 68719468478 = true := by decide +kernel
theorem v137438936958 : checked 36 137438936958 = true := by decide +kernel
theorem v274877873918 : checked 37 274877873918 = true := by decide +kernel
theorem v549755747838 : checked 38 549755747838 = true := by decide +kernel
theorem v1099511495678 : checked 39 1099511495678 = true := by decide +kernel
theorem v2199022991358 : checked 40 2199022991358 = true := by decide +kernel
theorem v2199022991359 : checked 40 2199022991359 = true := by decide +kernel
theorem v1099511495679 : checked 39 1099511495679 = true := join 39 1099511495679 (by decide +kernel) v2199022991358 v2199022991359
theorem v549755747839 : checked 38 549755747839 = true := join 38 549755747839 (by decide +kernel) v1099511495678 v1099511495679
theorem v274877873919 : checked 37 274877873919 = true := join 37 274877873919 (by decide +kernel) v549755747838 v549755747839
theorem v137438936959 : checked 36 137438936959 = true := join 36 137438936959 (by decide +kernel) v274877873918 v274877873919
theorem v68719468479 : checked 35 68719468479 = true := join 35 68719468479 (by decide +kernel) v137438936958 v137438936959
theorem v34359734239 : checked 34 34359734239 = true := join 34 34359734239 (by decide +kernel) v68719468478 v68719468479
theorem v17179867119 : checked 33 17179867119 = true := join 33 17179867119 (by decide +kernel) v34359734238 v34359734239
theorem v8589933559 : checked 32 8589933559 = true := join 32 8589933559 (by decide +kernel) v17179867118 v17179867119
theorem v4294966779 : checked 31 4294966779 = true := join 31 4294966779 (by decide +kernel) v8589933558 v8589933559
theorem v2147483389 : checked 30 2147483389 = true := join 30 2147483389 (by decide +kernel) v4294966778 v4294966779
theorem v1073741694 : checked 29 1073741694 = true := join 29 1073741694 (by decide +kernel) v2147483388 v2147483389
theorem v4294966780 : checked 31 4294966780 = true := by decide +kernel
theorem v8589933562 : checked 32 8589933562 = true := by decide +kernel
theorem v17179867126 : checked 33 17179867126 = true := by decide +kernel
theorem v34359734254 : checked 34 34359734254 = true := by decide +kernel
theorem v68719468510 : checked 35 68719468510 = true := by decide +kernel
theorem v137438937022 : checked 36 137438937022 = true := by decide +kernel
theorem v274877874046 : checked 37 274877874046 = true := by decide +kernel
theorem v549755748094 : checked 38 549755748094 = true := by decide +kernel
theorem v1099511496190 : checked 39 1099511496190 = true := by decide +kernel
theorem v2199022992382 : checked 40 2199022992382 = true := by decide +kernel
theorem v4398045984766 : checked 41 4398045984766 = true := by decide +kernel
theorem v4398045984767 : checked 41 4398045984767 = true := by decide +kernel
theorem v2199022992383 : checked 40 2199022992383 = true := join 40 2199022992383 (by decide +kernel) v4398045984766 v4398045984767
theorem v1099511496191 : checked 39 1099511496191 = true := join 39 1099511496191 (by decide +kernel) v2199022992382 v2199022992383
theorem v549755748095 : checked 38 549755748095 = true := join 38 549755748095 (by decide +kernel) v1099511496190 v1099511496191
theorem v274877874047 : checked 37 274877874047 = true := join 37 274877874047 (by decide +kernel) v549755748094 v549755748095
theorem v137438937023 : checked 36 137438937023 = true := join 36 137438937023 (by decide +kernel) v274877874046 v274877874047
theorem v68719468511 : checked 35 68719468511 = true := join 35 68719468511 (by decide +kernel) v137438937022 v137438937023
theorem v34359734255 : checked 34 34359734255 = true := join 34 34359734255 (by decide +kernel) v68719468510 v68719468511
theorem v17179867127 : checked 33 17179867127 = true := join 33 17179867127 (by decide +kernel) v34359734254 v34359734255
theorem v8589933563 : checked 32 8589933563 = true := join 32 8589933563 (by decide +kernel) v17179867126 v17179867127
theorem v4294966781 : checked 31 4294966781 = true := join 31 4294966781 (by decide +kernel) v8589933562 v8589933563
theorem v2147483390 : checked 30 2147483390 = true := join 30 2147483390 (by decide +kernel) v4294966780 v4294966781
theorem v8589933564 : checked 32 8589933564 = true := by decide +kernel
theorem v17179867130 : checked 33 17179867130 = true := by decide +kernel
theorem v34359734262 : checked 34 34359734262 = true := by decide +kernel
theorem v68719468526 : checked 35 68719468526 = true := by decide +kernel
theorem v137438937054 : checked 36 137438937054 = true := by decide +kernel
theorem v274877874110 : checked 37 274877874110 = true := by decide +kernel
theorem v549755748222 : checked 38 549755748222 = true := by decide +kernel
theorem v1099511496446 : checked 39 1099511496446 = true := by decide +kernel
theorem v2199022992894 : checked 40 2199022992894 = true := by decide +kernel
theorem v4398045985790 : checked 41 4398045985790 = true := by decide +kernel
theorem v8796091971582 : checked 42 8796091971582 = true := by decide +kernel
theorem v8796091971583 : checked 42 8796091971583 = true := by decide +kernel
theorem v4398045985791 : checked 41 4398045985791 = true := join 41 4398045985791 (by decide +kernel) v8796091971582 v8796091971583
theorem v2199022992895 : checked 40 2199022992895 = true := join 40 2199022992895 (by decide +kernel) v4398045985790 v4398045985791
theorem v1099511496447 : checked 39 1099511496447 = true := join 39 1099511496447 (by decide +kernel) v2199022992894 v2199022992895
theorem v549755748223 : checked 38 549755748223 = true := join 38 549755748223 (by decide +kernel) v1099511496446 v1099511496447
theorem v274877874111 : checked 37 274877874111 = true := join 37 274877874111 (by decide +kernel) v549755748222 v549755748223
theorem v137438937055 : checked 36 137438937055 = true := join 36 137438937055 (by decide +kernel) v274877874110 v274877874111
theorem v68719468527 : checked 35 68719468527 = true := join 35 68719468527 (by decide +kernel) v137438937054 v137438937055
theorem v34359734263 : checked 34 34359734263 = true := join 34 34359734263 (by decide +kernel) v68719468526 v68719468527
theorem v17179867131 : checked 33 17179867131 = true := join 33 17179867131 (by decide +kernel) v34359734262 v34359734263
theorem v8589933565 : checked 32 8589933565 = true := join 32 8589933565 (by decide +kernel) v17179867130 v17179867131
theorem v4294966782 : checked 31 4294966782 = true := join 31 4294966782 (by decide +kernel) v8589933564 v8589933565
theorem v17179867132 : checked 33 17179867132 = true := by decide +kernel
theorem v34359734266 : checked 34 34359734266 = true := by decide +kernel
theorem v68719468534 : checked 35 68719468534 = true := by decide +kernel
theorem v137438937070 : checked 36 137438937070 = true := by decide +kernel
theorem v274877874142 : checked 37 274877874142 = true := by decide +kernel
theorem v549755748286 : checked 38 549755748286 = true := by decide +kernel
theorem v1099511496574 : checked 39 1099511496574 = true := by decide +kernel
theorem v2199022993150 : checked 40 2199022993150 = true := by decide +kernel
theorem v4398045986302 : checked 41 4398045986302 = true := by decide +kernel
theorem v4398045986303 : checked 41 4398045986303 = true := by decide +kernel
theorem v2199022993151 : checked 40 2199022993151 = true := join 40 2199022993151 (by decide +kernel) v4398045986302 v4398045986303
theorem v1099511496575 : checked 39 1099511496575 = true := join 39 1099511496575 (by decide +kernel) v2199022993150 v2199022993151
theorem v549755748287 : checked 38 549755748287 = true := join 38 549755748287 (by decide +kernel) v1099511496574 v1099511496575
theorem v274877874143 : checked 37 274877874143 = true := join 37 274877874143 (by decide +kernel) v549755748286 v549755748287
theorem v137438937071 : checked 36 137438937071 = true := join 36 137438937071 (by decide +kernel) v274877874142 v274877874143
theorem v68719468535 : checked 35 68719468535 = true := join 35 68719468535 (by decide +kernel) v137438937070 v137438937071
theorem v34359734267 : checked 34 34359734267 = true := join 34 34359734267 (by decide +kernel) v68719468534 v68719468535
theorem v17179867133 : checked 33 17179867133 = true := join 33 17179867133 (by decide +kernel) v34359734266 v34359734267
theorem v8589933566 : checked 32 8589933566 = true := join 32 8589933566 (by decide +kernel) v17179867132 v17179867133
theorem v34359734268 : checked 34 34359734268 = true := by decide +kernel
theorem v68719468538 : checked 35 68719468538 = true := by decide +kernel
theorem v137438937078 : checked 36 137438937078 = true := by decide +kernel
theorem v274877874158 : checked 37 274877874158 = true := by decide +kernel
theorem v549755748318 : checked 38 549755748318 = true := by decide +kernel
theorem v1099511496638 : checked 39 1099511496638 = true := by decide +kernel
theorem v2199022993278 : checked 40 2199022993278 = true := by decide +kernel
theorem v4398045986558 : checked 41 4398045986558 = true := by decide +kernel
theorem v8796091973118 : checked 42 8796091973118 = true := by decide +kernel
theorem v8796091973119 : checked 42 8796091973119 = true := by decide +kernel
theorem v4398045986559 : checked 41 4398045986559 = true := join 41 4398045986559 (by decide +kernel) v8796091973118 v8796091973119
theorem v2199022993279 : checked 40 2199022993279 = true := join 40 2199022993279 (by decide +kernel) v4398045986558 v4398045986559
theorem v1099511496639 : checked 39 1099511496639 = true := join 39 1099511496639 (by decide +kernel) v2199022993278 v2199022993279
theorem v549755748319 : checked 38 549755748319 = true := join 38 549755748319 (by decide +kernel) v1099511496638 v1099511496639
theorem v274877874159 : checked 37 274877874159 = true := join 37 274877874159 (by decide +kernel) v549755748318 v549755748319
theorem v137438937079 : checked 36 137438937079 = true := join 36 137438937079 (by decide +kernel) v274877874158 v274877874159
theorem v68719468539 : checked 35 68719468539 = true := join 35 68719468539 (by decide +kernel) v137438937078 v137438937079
theorem v34359734269 : checked 34 34359734269 = true := join 34 34359734269 (by decide +kernel) v68719468538 v68719468539
theorem v17179867134 : checked 33 17179867134 = true := join 33 17179867134 (by decide +kernel) v34359734268 v34359734269
theorem v68719468540 : checked 35 68719468540 = true := by decide +kernel
theorem v137438937082 : checked 36 137438937082 = true := by decide +kernel
theorem v274877874166 : checked 37 274877874166 = true := by decide +kernel
theorem v549755748334 : checked 38 549755748334 = true := by decide +kernel
theorem v1099511496670 : checked 39 1099511496670 = true := by decide +kernel
theorem v2199022993342 : checked 40 2199022993342 = true := by decide +kernel
theorem v4398045986686 : checked 41 4398045986686 = true := by decide +kernel
theorem v4398045986687 : checked 41 4398045986687 = true := by decide +kernel
theorem v2199022993343 : checked 40 2199022993343 = true := join 40 2199022993343 (by decide +kernel) v4398045986686 v4398045986687
theorem v1099511496671 : checked 39 1099511496671 = true := join 39 1099511496671 (by decide +kernel) v2199022993342 v2199022993343
theorem v549755748335 : checked 38 549755748335 = true := join 38 549755748335 (by decide +kernel) v1099511496670 v1099511496671
theorem v274877874167 : checked 37 274877874167 = true := join 37 274877874167 (by decide +kernel) v549755748334 v549755748335
theorem v137438937083 : checked 36 137438937083 = true := join 36 137438937083 (by decide +kernel) v274877874166 v274877874167
theorem v68719468541 : checked 35 68719468541 = true := join 35 68719468541 (by decide +kernel) v137438937082 v137438937083
theorem v34359734270 : checked 34 34359734270 = true := join 34 34359734270 (by decide +kernel) v68719468540 v68719468541
theorem v137438937084 : checked 36 137438937084 = true := by decide +kernel
theorem v274877874170 : checked 37 274877874170 = true := by decide +kernel
theorem v549755748342 : checked 38 549755748342 = true := by decide +kernel
theorem v1099511496686 : checked 39 1099511496686 = true := by decide +kernel
theorem v2199022993374 : checked 40 2199022993374 = true := by decide +kernel
theorem v4398045986750 : checked 41 4398045986750 = true := by decide +kernel
theorem v8796091973502 : checked 42 8796091973502 = true := by decide +kernel
theorem v8796091973503 : checked 42 8796091973503 = true := by decide +kernel
theorem v4398045986751 : checked 41 4398045986751 = true := join 41 4398045986751 (by decide +kernel) v8796091973502 v8796091973503
theorem v2199022993375 : checked 40 2199022993375 = true := join 40 2199022993375 (by decide +kernel) v4398045986750 v4398045986751
theorem v1099511496687 : checked 39 1099511496687 = true := join 39 1099511496687 (by decide +kernel) v2199022993374 v2199022993375
theorem v549755748343 : checked 38 549755748343 = true := join 38 549755748343 (by decide +kernel) v1099511496686 v1099511496687
theorem v274877874171 : checked 37 274877874171 = true := join 37 274877874171 (by decide +kernel) v549755748342 v549755748343
theorem v137438937085 : checked 36 137438937085 = true := join 36 137438937085 (by decide +kernel) v274877874170 v274877874171
theorem v68719468542 : checked 35 68719468542 = true := join 35 68719468542 (by decide +kernel) v137438937084 v137438937085
theorem v274877874172 : checked 37 274877874172 = true := by decide +kernel
theorem v549755748346 : checked 38 549755748346 = true := by decide +kernel
theorem v1099511496694 : checked 39 1099511496694 = true := by decide +kernel
theorem v2199022993390 : checked 40 2199022993390 = true := by decide +kernel
theorem v4398045986782 : checked 41 4398045986782 = true := by decide +kernel
theorem v4398045986783 : checked 41 4398045986783 = true := by decide +kernel
theorem v2199022993391 : checked 40 2199022993391 = true := join 40 2199022993391 (by decide +kernel) v4398045986782 v4398045986783
theorem v1099511496695 : checked 39 1099511496695 = true := join 39 1099511496695 (by decide +kernel) v2199022993390 v2199022993391
theorem v549755748347 : checked 38 549755748347 = true := join 38 549755748347 (by decide +kernel) v1099511496694 v1099511496695
theorem v274877874173 : checked 37 274877874173 = true := join 37 274877874173 (by decide +kernel) v549755748346 v549755748347
theorem v137438937086 : checked 36 137438937086 = true := join 36 137438937086 (by decide +kernel) v274877874172 v274877874173
theorem v549755748348 : checked 38 549755748348 = true := by decide +kernel
theorem v1099511496698 : checked 39 1099511496698 = true := by decide +kernel
theorem v2199022993398 : checked 40 2199022993398 = true := by decide +kernel
theorem v4398045986798 : checked 41 4398045986798 = true := by decide +kernel
theorem v4398045986799 : checked 41 4398045986799 = true := by decide +kernel
theorem v2199022993399 : checked 40 2199022993399 = true := join 40 2199022993399 (by decide +kernel) v4398045986798 v4398045986799
theorem v1099511496699 : checked 39 1099511496699 = true := join 39 1099511496699 (by decide +kernel) v2199022993398 v2199022993399
theorem v549755748349 : checked 38 549755748349 = true := join 38 549755748349 (by decide +kernel) v1099511496698 v1099511496699
theorem v274877874174 : checked 37 274877874174 = true := join 37 274877874174 (by decide +kernel) v549755748348 v549755748349
theorem v1099511496700 : checked 39 1099511496700 = true := by decide +kernel
theorem v2199022993402 : checked 40 2199022993402 = true := by decide +kernel
theorem v4398045986806 : checked 41 4398045986806 = true := by decide +kernel
theorem v4398045986807 : checked 41 4398045986807 = true := by decide +kernel
theorem v2199022993403 : checked 40 2199022993403 = true := join 40 2199022993403 (by decide +kernel) v4398045986806 v4398045986807
theorem v1099511496701 : checked 39 1099511496701 = true := join 39 1099511496701 (by decide +kernel) v2199022993402 v2199022993403
theorem v549755748350 : checked 38 549755748350 = true := join 38 549755748350 (by decide +kernel) v1099511496700 v1099511496701
theorem v2199022993404 : checked 40 2199022993404 = true := by decide +kernel
theorem v4398045986810 : checked 41 4398045986810 = true := by decide +kernel
theorem v8796091973622 : checked 42 8796091973622 = true := by decide +kernel
theorem v8796091973623 : checked 42 8796091973623 = true := by decide +kernel
theorem v4398045986811 : checked 41 4398045986811 = true := join 41 4398045986811 (by decide +kernel) v8796091973622 v8796091973623
theorem v2199022993405 : checked 40 2199022993405 = true := join 40 2199022993405 (by decide +kernel) v4398045986810 v4398045986811
theorem v1099511496702 : checked 39 1099511496702 = true := join 39 1099511496702 (by decide +kernel) v2199022993404 v2199022993405
theorem v4398045986812 : checked 41 4398045986812 = true := by decide +kernel
theorem v8796091973626 : checked 42 8796091973626 = true := by decide +kernel
theorem v8796091973627 : checked 42 8796091973627 = true := by decide +kernel
theorem v4398045986813 : checked 41 4398045986813 = true := join 41 4398045986813 (by decide +kernel) v8796091973626 v8796091973627
theorem v2199022993406 : checked 40 2199022993406 = true := join 40 2199022993406 (by decide +kernel) v4398045986812 v4398045986813
theorem v8796091973628 : checked 42 8796091973628 = true := by decide +kernel
theorem v8796091973629 : checked 42 8796091973629 = true := by decide +kernel
theorem v4398045986814 : checked 41 4398045986814 = true := join 41 4398045986814 (by decide +kernel) v8796091973628 v8796091973629
theorem v17592183947260 : checked 43 17592183947260 = true := by decide +kernel
theorem v17592183947261 : checked 43 17592183947261 = true := by decide +kernel
theorem v8796091973630 : checked 42 8796091973630 = true := join 42 8796091973630 (by decide +kernel) v17592183947260 v17592183947261
theorem v17592183947262 : checked 43 17592183947262 = true := by decide +kernel
theorem v35184367894526 : checked 44 35184367894526 = true := by decide +kernel
theorem v70368735789054 : checked 45 70368735789054 = true := by decide +kernel
theorem v140737471578110 : checked 46 140737471578110 = true := by decide +kernel
theorem v281474943156222 : checked 47 281474943156222 = true := by decide +kernel
theorem v562949886312446 : checked 48 562949886312446 = true := by decide +kernel
theorem v1125899772624894 : checked 49 1125899772624894 = true := by decide +kernel
theorem v2251799545249790 : checked 50 2251799545249790 = true := by decide +kernel
theorem v4503599090499582 : checked 51 4503599090499582 = true := by decide +kernel
theorem v9007198180999166 : checked 52 9007198180999166 = true := by decide +kernel
theorem v18014396361998334 : checked 53 18014396361998334 = true := by decide +kernel
theorem v36028792723996670 : checked 54 36028792723996670 = true := by decide +kernel
theorem v36028792723996671 : checked 54 36028792723996671 = true := by decide +kernel
theorem v18014396361998335 : checked 53 18014396361998335 = true := join 53 18014396361998335 (by decide +kernel) v36028792723996670 v36028792723996671
theorem v9007198180999167 : checked 52 9007198180999167 = true := join 52 9007198180999167 (by decide +kernel) v18014396361998334 v18014396361998335
theorem v4503599090499583 : checked 51 4503599090499583 = true := join 51 4503599090499583 (by decide +kernel) v9007198180999166 v9007198180999167
theorem v2251799545249791 : checked 50 2251799545249791 = true := join 50 2251799545249791 (by decide +kernel) v4503599090499582 v4503599090499583
theorem v1125899772624895 : checked 49 1125899772624895 = true := join 49 1125899772624895 (by decide +kernel) v2251799545249790 v2251799545249791
theorem v562949886312447 : checked 48 562949886312447 = true := join 48 562949886312447 (by decide +kernel) v1125899772624894 v1125899772624895
theorem v281474943156223 : checked 47 281474943156223 = true := join 47 281474943156223 (by decide +kernel) v562949886312446 v562949886312447
theorem v140737471578111 : checked 46 140737471578111 = true := join 46 140737471578111 (by decide +kernel) v281474943156222 v281474943156223
theorem v70368735789055 : checked 45 70368735789055 = true := join 45 70368735789055 (by decide +kernel) v140737471578110 v140737471578111
theorem v35184367894527 : checked 44 35184367894527 = true := join 44 35184367894527 (by decide +kernel) v70368735789054 v70368735789055
theorem v17592183947263 : checked 43 17592183947263 = true := join 43 17592183947263 (by decide +kernel) v35184367894526 v35184367894527
theorem v8796091973631 : checked 42 8796091973631 = true := join 42 8796091973631 (by decide +kernel) v17592183947262 v17592183947263
theorem v4398045986815 : checked 41 4398045986815 = true := join 41 4398045986815 (by decide +kernel) v8796091973630 v8796091973631
theorem v2199022993407 : checked 40 2199022993407 = true := join 40 2199022993407 (by decide +kernel) v4398045986814 v4398045986815
theorem v1099511496703 : checked 39 1099511496703 = true := join 39 1099511496703 (by decide +kernel) v2199022993406 v2199022993407
theorem v549755748351 : checked 38 549755748351 = true := join 38 549755748351 (by decide +kernel) v1099511496702 v1099511496703
theorem v274877874175 : checked 37 274877874175 = true := join 37 274877874175 (by decide +kernel) v549755748350 v549755748351
theorem v137438937087 : checked 36 137438937087 = true := join 36 137438937087 (by decide +kernel) v274877874174 v274877874175
theorem v68719468543 : checked 35 68719468543 = true := join 35 68719468543 (by decide +kernel) v137438937086 v137438937087
theorem v34359734271 : checked 34 34359734271 = true := join 34 34359734271 (by decide +kernel) v68719468542 v68719468543
theorem v17179867135 : checked 33 17179867135 = true := join 33 17179867135 (by decide +kernel) v34359734270 v34359734271
theorem v8589933567 : checked 32 8589933567 = true := join 32 8589933567 (by decide +kernel) v17179867134 v17179867135
theorem v4294966783 : checked 31 4294966783 = true := join 31 4294966783 (by decide +kernel) v8589933566 v8589933567
theorem v2147483391 : checked 30 2147483391 = true := join 30 2147483391 (by decide +kernel) v4294966782 v4294966783
theorem v1073741695 : checked 29 1073741695 = true := join 29 1073741695 (by decide +kernel) v2147483390 v2147483391
theorem v536870847 : checked 28 536870847 = true := join 28 536870847 (by decide +kernel) v1073741694 v1073741695
theorem v268435423 : checked 27 268435423 = true := join 27 268435423 (by decide +kernel) v536870846 v536870847

end Erdos789
