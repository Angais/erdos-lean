import ErdosNotes.P789.Input

set_option maxRecDepth 8192
set_option maxHeartbeats 0
namespace Erdos789

theorem v4294966268 : checked 31 4294966268 = true := by decide +kernel
theorem v8589932538 : checked 32 8589932538 = true := by decide +kernel
theorem v17179865078 : checked 33 17179865078 = true := by decide +kernel
theorem v34359730158 : checked 34 34359730158 = true := by decide +kernel
theorem v68719460318 : checked 35 68719460318 = true := by decide +kernel
theorem v137438920638 : checked 36 137438920638 = true := by decide +kernel
theorem v274877841278 : checked 37 274877841278 = true := by decide +kernel
theorem v549755682558 : checked 38 549755682558 = true := by decide +kernel
theorem v1099511365118 : checked 39 1099511365118 = true := by decide +kernel
theorem v2199022730238 : checked 40 2199022730238 = true := by decide +kernel
theorem v4398045460478 : checked 41 4398045460478 = true := by decide +kernel
theorem v8796090920958 : checked 42 8796090920958 = true := by decide +kernel
theorem v8796090920959 : checked 42 8796090920959 = true := by decide +kernel
theorem v4398045460479 : checked 41 4398045460479 = true := join 41 4398045460479 (by decide +kernel) v8796090920958 v8796090920959
theorem v2199022730239 : checked 40 2199022730239 = true := join 40 2199022730239 (by decide +kernel) v4398045460478 v4398045460479
theorem v1099511365119 : checked 39 1099511365119 = true := join 39 1099511365119 (by decide +kernel) v2199022730238 v2199022730239
theorem v549755682559 : checked 38 549755682559 = true := join 38 549755682559 (by decide +kernel) v1099511365118 v1099511365119
theorem v274877841279 : checked 37 274877841279 = true := join 37 274877841279 (by decide +kernel) v549755682558 v549755682559
theorem v137438920639 : checked 36 137438920639 = true := join 36 137438920639 (by decide +kernel) v274877841278 v274877841279
theorem v68719460319 : checked 35 68719460319 = true := join 35 68719460319 (by decide +kernel) v137438920638 v137438920639
theorem v34359730159 : checked 34 34359730159 = true := join 34 34359730159 (by decide +kernel) v68719460318 v68719460319
theorem v17179865079 : checked 33 17179865079 = true := join 33 17179865079 (by decide +kernel) v34359730158 v34359730159
theorem v8589932539 : checked 32 8589932539 = true := join 32 8589932539 (by decide +kernel) v17179865078 v17179865079
theorem v4294966269 : checked 31 4294966269 = true := join 31 4294966269 (by decide +kernel) v8589932538 v8589932539
theorem v2147483134 : checked 30 2147483134 = true := join 30 2147483134 (by decide +kernel) v4294966268 v4294966269
theorem v8589932540 : checked 32 8589932540 = true := by decide +kernel
theorem v17179865082 : checked 33 17179865082 = true := by decide +kernel
theorem v34359730166 : checked 34 34359730166 = true := by decide +kernel
theorem v68719460334 : checked 35 68719460334 = true := by decide +kernel
theorem v137438920670 : checked 36 137438920670 = true := by decide +kernel
theorem v274877841342 : checked 37 274877841342 = true := by decide +kernel
theorem v549755682686 : checked 38 549755682686 = true := by decide +kernel
theorem v1099511365374 : checked 39 1099511365374 = true := by decide +kernel
theorem v2199022730750 : checked 40 2199022730750 = true := by decide +kernel
theorem v4398045461502 : checked 41 4398045461502 = true := by decide +kernel
theorem v8796090923006 : checked 42 8796090923006 = true := by decide +kernel
theorem v17592181846014 : checked 43 17592181846014 = true := by decide +kernel
theorem v17592181846015 : checked 43 17592181846015 = true := by decide +kernel
theorem v8796090923007 : checked 42 8796090923007 = true := join 42 8796090923007 (by decide +kernel) v17592181846014 v17592181846015
theorem v4398045461503 : checked 41 4398045461503 = true := join 41 4398045461503 (by decide +kernel) v8796090923006 v8796090923007
theorem v2199022730751 : checked 40 2199022730751 = true := join 40 2199022730751 (by decide +kernel) v4398045461502 v4398045461503
theorem v1099511365375 : checked 39 1099511365375 = true := join 39 1099511365375 (by decide +kernel) v2199022730750 v2199022730751
theorem v549755682687 : checked 38 549755682687 = true := join 38 549755682687 (by decide +kernel) v1099511365374 v1099511365375
theorem v274877841343 : checked 37 274877841343 = true := join 37 274877841343 (by decide +kernel) v549755682686 v549755682687
theorem v137438920671 : checked 36 137438920671 = true := join 36 137438920671 (by decide +kernel) v274877841342 v274877841343
theorem v68719460335 : checked 35 68719460335 = true := join 35 68719460335 (by decide +kernel) v137438920670 v137438920671
theorem v34359730167 : checked 34 34359730167 = true := join 34 34359730167 (by decide +kernel) v68719460334 v68719460335
theorem v17179865083 : checked 33 17179865083 = true := join 33 17179865083 (by decide +kernel) v34359730166 v34359730167
theorem v8589932541 : checked 32 8589932541 = true := join 32 8589932541 (by decide +kernel) v17179865082 v17179865083
theorem v4294966270 : checked 31 4294966270 = true := join 31 4294966270 (by decide +kernel) v8589932540 v8589932541
theorem v17179865084 : checked 33 17179865084 = true := by decide +kernel
theorem v34359730170 : checked 34 34359730170 = true := by decide +kernel
theorem v68719460342 : checked 35 68719460342 = true := by decide +kernel
theorem v137438920686 : checked 36 137438920686 = true := by decide +kernel
theorem v274877841374 : checked 37 274877841374 = true := by decide +kernel
theorem v549755682750 : checked 38 549755682750 = true := by decide +kernel
theorem v1099511365502 : checked 39 1099511365502 = true := by decide +kernel
theorem v2199022731006 : checked 40 2199022731006 = true := by decide +kernel
theorem v4398045462014 : checked 41 4398045462014 = true := by decide +kernel
theorem v4398045462015 : checked 41 4398045462015 = true := by decide +kernel
theorem v2199022731007 : checked 40 2199022731007 = true := join 40 2199022731007 (by decide +kernel) v4398045462014 v4398045462015
theorem v1099511365503 : checked 39 1099511365503 = true := join 39 1099511365503 (by decide +kernel) v2199022731006 v2199022731007
theorem v549755682751 : checked 38 549755682751 = true := join 38 549755682751 (by decide +kernel) v1099511365502 v1099511365503
theorem v274877841375 : checked 37 274877841375 = true := join 37 274877841375 (by decide +kernel) v549755682750 v549755682751
theorem v137438920687 : checked 36 137438920687 = true := join 36 137438920687 (by decide +kernel) v274877841374 v274877841375
theorem v68719460343 : checked 35 68719460343 = true := join 35 68719460343 (by decide +kernel) v137438920686 v137438920687
theorem v34359730171 : checked 34 34359730171 = true := join 34 34359730171 (by decide +kernel) v68719460342 v68719460343
theorem v17179865085 : checked 33 17179865085 = true := join 33 17179865085 (by decide +kernel) v34359730170 v34359730171
theorem v8589932542 : checked 32 8589932542 = true := join 32 8589932542 (by decide +kernel) v17179865084 v17179865085
theorem v34359730172 : checked 34 34359730172 = true := by decide +kernel
theorem v68719460346 : checked 35 68719460346 = true := by decide +kernel
theorem v137438920694 : checked 36 137438920694 = true := by decide +kernel
theorem v274877841390 : checked 37 274877841390 = true := by decide +kernel
theorem v549755682782 : checked 38 549755682782 = true := by decide +kernel
theorem v1099511365566 : checked 39 1099511365566 = true := by decide +kernel
theorem v2199022731134 : checked 40 2199022731134 = true := by decide +kernel
theorem v4398045462270 : checked 41 4398045462270 = true := by decide +kernel
theorem v8796090924542 : checked 42 8796090924542 = true := by decide +kernel
theorem v8796090924543 : checked 42 8796090924543 = true := by decide +kernel
theorem v4398045462271 : checked 41 4398045462271 = true := join 41 4398045462271 (by decide +kernel) v8796090924542 v8796090924543
theorem v2199022731135 : checked 40 2199022731135 = true := join 40 2199022731135 (by decide +kernel) v4398045462270 v4398045462271
theorem v1099511365567 : checked 39 1099511365567 = true := join 39 1099511365567 (by decide +kernel) v2199022731134 v2199022731135
theorem v549755682783 : checked 38 549755682783 = true := join 38 549755682783 (by decide +kernel) v1099511365566 v1099511365567
theorem v274877841391 : checked 37 274877841391 = true := join 37 274877841391 (by decide +kernel) v549755682782 v549755682783
theorem v137438920695 : checked 36 137438920695 = true := join 36 137438920695 (by decide +kernel) v274877841390 v274877841391
theorem v68719460347 : checked 35 68719460347 = true := join 35 68719460347 (by decide +kernel) v137438920694 v137438920695
theorem v34359730173 : checked 34 34359730173 = true := join 34 34359730173 (by decide +kernel) v68719460346 v68719460347
theorem v17179865086 : checked 33 17179865086 = true := join 33 17179865086 (by decide +kernel) v34359730172 v34359730173
theorem v68719460348 : checked 35 68719460348 = true := by decide +kernel
theorem v137438920698 : checked 36 137438920698 = true := by decide +kernel
theorem v274877841398 : checked 37 274877841398 = true := by decide +kernel
theorem v549755682798 : checked 38 549755682798 = true := by decide +kernel
theorem v1099511365598 : checked 39 1099511365598 = true := by decide +kernel
theorem v2199022731198 : checked 40 2199022731198 = true := by decide +kernel
theorem v4398045462398 : checked 41 4398045462398 = true := by decide +kernel
theorem v4398045462399 : checked 41 4398045462399 = true := by decide +kernel
theorem v2199022731199 : checked 40 2199022731199 = true := join 40 2199022731199 (by decide +kernel) v4398045462398 v4398045462399
theorem v1099511365599 : checked 39 1099511365599 = true := join 39 1099511365599 (by decide +kernel) v2199022731198 v2199022731199
theorem v549755682799 : checked 38 549755682799 = true := join 38 549755682799 (by decide +kernel) v1099511365598 v1099511365599
theorem v274877841399 : checked 37 274877841399 = true := join 37 274877841399 (by decide +kernel) v549755682798 v549755682799
theorem v137438920699 : checked 36 137438920699 = true := join 36 137438920699 (by decide +kernel) v274877841398 v274877841399
theorem v68719460349 : checked 35 68719460349 = true := join 35 68719460349 (by decide +kernel) v137438920698 v137438920699
theorem v34359730174 : checked 34 34359730174 = true := join 34 34359730174 (by decide +kernel) v68719460348 v68719460349
theorem v137438920700 : checked 36 137438920700 = true := by decide +kernel
theorem v274877841402 : checked 37 274877841402 = true := by decide +kernel
theorem v549755682806 : checked 38 549755682806 = true := by decide +kernel
theorem v1099511365614 : checked 39 1099511365614 = true := by decide +kernel
theorem v2199022731230 : checked 40 2199022731230 = true := by decide +kernel
theorem v4398045462462 : checked 41 4398045462462 = true := by decide +kernel
theorem v8796090924926 : checked 42 8796090924926 = true := by decide +kernel
theorem v17592181849854 : checked 43 17592181849854 = true := by decide +kernel
theorem v35184363699710 : checked 44 35184363699710 = true := by decide +kernel
theorem v70368727399422 : checked 45 70368727399422 = true := by decide +kernel
theorem v70368727399423 : checked 45 70368727399423 = true := by decide +kernel
theorem v35184363699711 : checked 44 35184363699711 = true := join 44 35184363699711 (by decide +kernel) v70368727399422 v70368727399423
theorem v17592181849855 : checked 43 17592181849855 = true := join 43 17592181849855 (by decide +kernel) v35184363699710 v35184363699711
theorem v8796090924927 : checked 42 8796090924927 = true := join 42 8796090924927 (by decide +kernel) v17592181849854 v17592181849855
theorem v4398045462463 : checked 41 4398045462463 = true := join 41 4398045462463 (by decide +kernel) v8796090924926 v8796090924927
theorem v2199022731231 : checked 40 2199022731231 = true := join 40 2199022731231 (by decide +kernel) v4398045462462 v4398045462463
theorem v1099511365615 : checked 39 1099511365615 = true := join 39 1099511365615 (by decide +kernel) v2199022731230 v2199022731231
theorem v549755682807 : checked 38 549755682807 = true := join 38 549755682807 (by decide +kernel) v1099511365614 v1099511365615
theorem v274877841403 : checked 37 274877841403 = true := join 37 274877841403 (by decide +kernel) v549755682806 v549755682807
theorem v137438920701 : checked 36 137438920701 = true := join 36 137438920701 (by decide +kernel) v274877841402 v274877841403
theorem v68719460350 : checked 35 68719460350 = true := join 35 68719460350 (by decide +kernel) v137438920700 v137438920701
theorem v274877841404 : checked 37 274877841404 = true := by decide +kernel
theorem v549755682810 : checked 38 549755682810 = true := by decide +kernel
theorem v1099511365622 : checked 39 1099511365622 = true := by decide +kernel
theorem v2199022731246 : checked 40 2199022731246 = true := by decide +kernel
theorem v2199022731247 : checked 40 2199022731247 = true := by decide +kernel
theorem v1099511365623 : checked 39 1099511365623 = true := join 39 1099511365623 (by decide +kernel) v2199022731246 v2199022731247
theorem v549755682811 : checked 38 549755682811 = true := join 38 549755682811 (by decide +kernel) v1099511365622 v1099511365623
theorem v274877841405 : checked 37 274877841405 = true := join 37 274877841405 (by decide +kernel) v549755682810 v549755682811
theorem v137438920702 : checked 36 137438920702 = true := join 36 137438920702 (by decide +kernel) v274877841404 v274877841405
theorem v549755682812 : checked 38 549755682812 = true := by decide +kernel
theorem v1099511365626 : checked 39 1099511365626 = true := by decide +kernel
theorem v2199022731254 : checked 40 2199022731254 = true := by decide +kernel
theorem v4398045462510 : checked 41 4398045462510 = true := by decide +kernel
theorem v4398045462511 : checked 41 4398045462511 = true := by decide +kernel
theorem v2199022731255 : checked 40 2199022731255 = true := join 40 2199022731255 (by decide +kernel) v4398045462510 v4398045462511
theorem v1099511365627 : checked 39 1099511365627 = true := join 39 1099511365627 (by decide +kernel) v2199022731254 v2199022731255
theorem v549755682813 : checked 38 549755682813 = true := join 38 549755682813 (by decide +kernel) v1099511365626 v1099511365627
theorem v274877841406 : checked 37 274877841406 = true := join 37 274877841406 (by decide +kernel) v549755682812 v549755682813
theorem v1099511365628 : checked 39 1099511365628 = true := by decide +kernel
theorem v2199022731258 : checked 40 2199022731258 = true := by decide +kernel
theorem v4398045462518 : checked 41 4398045462518 = true := by decide +kernel
theorem v8796090925038 : checked 42 8796090925038 = true := by decide +kernel
theorem v8796090925039 : checked 42 8796090925039 = true := by decide +kernel
theorem v4398045462519 : checked 41 4398045462519 = true := join 41 4398045462519 (by decide +kernel) v8796090925038 v8796090925039
theorem v2199022731259 : checked 40 2199022731259 = true := join 40 2199022731259 (by decide +kernel) v4398045462518 v4398045462519
theorem v1099511365629 : checked 39 1099511365629 = true := join 39 1099511365629 (by decide +kernel) v2199022731258 v2199022731259
theorem v549755682814 : checked 38 549755682814 = true := join 38 549755682814 (by decide +kernel) v1099511365628 v1099511365629
theorem v2199022731260 : checked 40 2199022731260 = true := by decide +kernel
theorem v4398045462522 : checked 41 4398045462522 = true := by decide +kernel
theorem v8796090925046 : checked 42 8796090925046 = true := by decide +kernel
theorem v17592181850094 : checked 43 17592181850094 = true := by decide +kernel
theorem v17592181850095 : checked 43 17592181850095 = true := by decide +kernel
theorem v8796090925047 : checked 42 8796090925047 = true := join 42 8796090925047 (by decide +kernel) v17592181850094 v17592181850095
theorem v4398045462523 : checked 41 4398045462523 = true := join 41 4398045462523 (by decide +kernel) v8796090925046 v8796090925047
theorem v2199022731261 : checked 40 2199022731261 = true := join 40 2199022731261 (by decide +kernel) v4398045462522 v4398045462523
theorem v1099511365630 : checked 39 1099511365630 = true := join 39 1099511365630 (by decide +kernel) v2199022731260 v2199022731261
theorem v4398045462524 : checked 41 4398045462524 = true := by decide +kernel
theorem v8796090925050 : checked 42 8796090925050 = true := by decide +kernel
theorem v8796090925051 : checked 42 8796090925051 = true := by decide +kernel
theorem v4398045462525 : checked 41 4398045462525 = true := join 41 4398045462525 (by decide +kernel) v8796090925050 v8796090925051
theorem v2199022731262 : checked 40 2199022731262 = true := join 40 2199022731262 (by decide +kernel) v4398045462524 v4398045462525
theorem v8796090925052 : checked 42 8796090925052 = true := by decide +kernel
theorem v8796090925053 : checked 42 8796090925053 = true := by decide +kernel
theorem v4398045462526 : checked 41 4398045462526 = true := join 41 4398045462526 (by decide +kernel) v8796090925052 v8796090925053
theorem v17592181850108 : checked 43 17592181850108 = true := by decide +kernel
theorem v35184363700218 : checked 44 35184363700218 = true := by decide +kernel
theorem v70368727400438 : checked 45 70368727400438 = true := by decide +kernel
theorem v70368727400439 : checked 45 70368727400439 = true := by decide +kernel
theorem v35184363700219 : checked 44 35184363700219 = true := join 44 35184363700219 (by decide +kernel) v70368727400438 v70368727400439
theorem v17592181850109 : checked 43 17592181850109 = true := join 43 17592181850109 (by decide +kernel) v35184363700218 v35184363700219
theorem v8796090925054 : checked 42 8796090925054 = true := join 42 8796090925054 (by decide +kernel) v17592181850108 v17592181850109
theorem v17592181850110 : checked 43 17592181850110 = true := by decide +kernel
theorem v35184363700222 : checked 44 35184363700222 = true := by decide +kernel
theorem v70368727400446 : checked 45 70368727400446 = true := by decide +kernel
theorem v140737454800894 : checked 46 140737454800894 = true := by decide +kernel
theorem v281474909601790 : checked 47 281474909601790 = true := by decide +kernel
theorem v562949819203582 : checked 48 562949819203582 = true := by decide +kernel
theorem v1125899638407166 : checked 49 1125899638407166 = true := by decide +kernel
theorem v2251799276814334 : checked 50 2251799276814334 = true := by decide +kernel
theorem v4503598553628670 : checked 51 4503598553628670 = true := by decide +kernel
theorem v9007197107257342 : checked 52 9007197107257342 = true := by decide +kernel
theorem v18014394214514686 : checked 53 18014394214514686 = true := by decide +kernel
theorem v36028788429029374 : checked 54 36028788429029374 = true := by decide +kernel
theorem v36028788429029375 : checked 54 36028788429029375 = true := by decide +kernel
theorem v18014394214514687 : checked 53 18014394214514687 = true := join 53 18014394214514687 (by decide +kernel) v36028788429029374 v36028788429029375
theorem v9007197107257343 : checked 52 9007197107257343 = true := join 52 9007197107257343 (by decide +kernel) v18014394214514686 v18014394214514687
theorem v4503598553628671 : checked 51 4503598553628671 = true := join 51 4503598553628671 (by decide +kernel) v9007197107257342 v9007197107257343
theorem v2251799276814335 : checked 50 2251799276814335 = true := join 50 2251799276814335 (by decide +kernel) v4503598553628670 v4503598553628671
theorem v1125899638407167 : checked 49 1125899638407167 = true := join 49 1125899638407167 (by decide +kernel) v2251799276814334 v2251799276814335
theorem v562949819203583 : checked 48 562949819203583 = true := join 48 562949819203583 (by decide +kernel) v1125899638407166 v1125899638407167
theorem v281474909601791 : checked 47 281474909601791 = true := join 47 281474909601791 (by decide +kernel) v562949819203582 v562949819203583
theorem v140737454800895 : checked 46 140737454800895 = true := join 46 140737454800895 (by decide +kernel) v281474909601790 v281474909601791
theorem v70368727400447 : checked 45 70368727400447 = true := join 45 70368727400447 (by decide +kernel) v140737454800894 v140737454800895
theorem v35184363700223 : checked 44 35184363700223 = true := join 44 35184363700223 (by decide +kernel) v70368727400446 v70368727400447
theorem v17592181850111 : checked 43 17592181850111 = true := join 43 17592181850111 (by decide +kernel) v35184363700222 v35184363700223
theorem v8796090925055 : checked 42 8796090925055 = true := join 42 8796090925055 (by decide +kernel) v17592181850110 v17592181850111
theorem v4398045462527 : checked 41 4398045462527 = true := join 41 4398045462527 (by decide +kernel) v8796090925054 v8796090925055
theorem v2199022731263 : checked 40 2199022731263 = true := join 40 2199022731263 (by decide +kernel) v4398045462526 v4398045462527
theorem v1099511365631 : checked 39 1099511365631 = true := join 39 1099511365631 (by decide +kernel) v2199022731262 v2199022731263
theorem v549755682815 : checked 38 549755682815 = true := join 38 549755682815 (by decide +kernel) v1099511365630 v1099511365631
theorem v274877841407 : checked 37 274877841407 = true := join 37 274877841407 (by decide +kernel) v549755682814 v549755682815
theorem v137438920703 : checked 36 137438920703 = true := join 36 137438920703 (by decide +kernel) v274877841406 v274877841407
theorem v68719460351 : checked 35 68719460351 = true := join 35 68719460351 (by decide +kernel) v137438920702 v137438920703
theorem v34359730175 : checked 34 34359730175 = true := join 34 34359730175 (by decide +kernel) v68719460350 v68719460351
theorem v17179865087 : checked 33 17179865087 = true := join 33 17179865087 (by decide +kernel) v34359730174 v34359730175
theorem v8589932543 : checked 32 8589932543 = true := join 32 8589932543 (by decide +kernel) v17179865086 v17179865087
theorem v4294966271 : checked 31 4294966271 = true := join 31 4294966271 (by decide +kernel) v8589932542 v8589932543
theorem v2147483135 : checked 30 2147483135 = true := join 30 2147483135 (by decide +kernel) v4294966270 v4294966271
theorem v1073741567 : checked 29 1073741567 = true := join 29 1073741567 (by decide +kernel) v2147483134 v2147483135
theorem v33554424 : checked 24 33554424 = true := by decide +kernel
theorem v67108850 : checked 25 67108850 = true := by decide +kernel
theorem v134217702 : checked 26 134217702 = true := by decide +kernel
theorem v268435406 : checked 27 268435406 = true := by decide +kernel
theorem v536870814 : checked 28 536870814 = true := by decide +kernel
theorem v1073741630 : checked 29 1073741630 = true := by decide +kernel
theorem v2147483262 : checked 30 2147483262 = true := by decide +kernel
theorem v4294966526 : checked 31 4294966526 = true := by decide +kernel
theorem v8589933054 : checked 32 8589933054 = true := by decide +kernel
theorem v17179866110 : checked 33 17179866110 = true := by decide +kernel
theorem v34359732222 : checked 34 34359732222 = true := by decide +kernel
theorem v68719464446 : checked 35 68719464446 = true := by decide +kernel
theorem v137438928894 : checked 36 137438928894 = true := by decide +kernel
theorem v274877857790 : checked 37 274877857790 = true := by decide +kernel
theorem v549755715582 : checked 38 549755715582 = true := by decide +kernel
theorem v1099511431166 : checked 39 1099511431166 = true := by decide +kernel
theorem v2199022862334 : checked 40 2199022862334 = true := by decide +kernel
theorem v4398045724670 : checked 41 4398045724670 = true := by decide +kernel
theorem v4398045724671 : checked 41 4398045724671 = true := by decide +kernel
theorem v2199022862335 : checked 40 2199022862335 = true := join 40 2199022862335 (by decide +kernel) v4398045724670 v4398045724671
theorem v1099511431167 : checked 39 1099511431167 = true := join 39 1099511431167 (by decide +kernel) v2199022862334 v2199022862335
theorem v549755715583 : checked 38 549755715583 = true := join 38 549755715583 (by decide +kernel) v1099511431166 v1099511431167
theorem v274877857791 : checked 37 274877857791 = true := join 37 274877857791 (by decide +kernel) v549755715582 v549755715583
theorem v137438928895 : checked 36 137438928895 = true := join 36 137438928895 (by decide +kernel) v274877857790 v274877857791
theorem v68719464447 : checked 35 68719464447 = true := join 35 68719464447 (by decide +kernel) v137438928894 v137438928895
theorem v34359732223 : checked 34 34359732223 = true := join 34 34359732223 (by decide +kernel) v68719464446 v68719464447
theorem v17179866111 : checked 33 17179866111 = true := join 33 17179866111 (by decide +kernel) v34359732222 v34359732223
theorem v8589933055 : checked 32 8589933055 = true := join 32 8589933055 (by decide +kernel) v17179866110 v17179866111
theorem v4294966527 : checked 31 4294966527 = true := join 31 4294966527 (by decide +kernel) v8589933054 v8589933055
theorem v2147483263 : checked 30 2147483263 = true := join 30 2147483263 (by decide +kernel) v4294966526 v4294966527
theorem v1073741631 : checked 29 1073741631 = true := join 29 1073741631 (by decide +kernel) v2147483262 v2147483263
theorem v536870815 : checked 28 536870815 = true := join 28 536870815 (by decide +kernel) v1073741630 v1073741631
theorem v268435407 : checked 27 268435407 = true := join 27 268435407 (by decide +kernel) v536870814 v536870815
theorem v134217703 : checked 26 134217703 = true := join 26 134217703 (by decide +kernel) v268435406 v268435407
theorem v67108851 : checked 25 67108851 = true := join 25 67108851 (by decide +kernel) v134217702 v134217703
theorem v33554425 : checked 24 33554425 = true := join 24 33554425 (by decide +kernel) v67108850 v67108851
theorem v16777212 : checked 23 16777212 = true := join 23 16777212 (by decide +kernel) v33554424 v33554425
theorem v67108852 : checked 25 67108852 = true := by decide +kernel
theorem v134217706 : checked 26 134217706 = true := by decide +kernel
theorem v268435414 : checked 27 268435414 = true := by decide +kernel
theorem v536870830 : checked 28 536870830 = true := by decide +kernel
theorem v1073741662 : checked 29 1073741662 = true := by decide +kernel
theorem v2147483326 : checked 30 2147483326 = true := by decide +kernel
theorem v4294966654 : checked 31 4294966654 = true := by decide +kernel
theorem v8589933310 : checked 32 8589933310 = true := by decide +kernel
theorem v17179866622 : checked 33 17179866622 = true := by decide +kernel
theorem v34359733246 : checked 34 34359733246 = true := by decide +kernel
theorem v68719466494 : checked 35 68719466494 = true := by decide +kernel
theorem v137438932990 : checked 36 137438932990 = true := by decide +kernel
theorem v274877865982 : checked 37 274877865982 = true := by decide +kernel
theorem v549755731966 : checked 38 549755731966 = true := by decide +kernel
theorem v1099511463934 : checked 39 1099511463934 = true := by decide +kernel
theorem v2199022927870 : checked 40 2199022927870 = true := by decide +kernel
theorem v2199022927871 : checked 40 2199022927871 = true := by decide +kernel
theorem v1099511463935 : checked 39 1099511463935 = true := join 39 1099511463935 (by decide +kernel) v2199022927870 v2199022927871
theorem v549755731967 : checked 38 549755731967 = true := join 38 549755731967 (by decide +kernel) v1099511463934 v1099511463935
theorem v274877865983 : checked 37 274877865983 = true := join 37 274877865983 (by decide +kernel) v549755731966 v549755731967
theorem v137438932991 : checked 36 137438932991 = true := join 36 137438932991 (by decide +kernel) v274877865982 v274877865983
theorem v68719466495 : checked 35 68719466495 = true := join 35 68719466495 (by decide +kernel) v137438932990 v137438932991
theorem v34359733247 : checked 34 34359733247 = true := join 34 34359733247 (by decide +kernel) v68719466494 v68719466495
theorem v17179866623 : checked 33 17179866623 = true := join 33 17179866623 (by decide +kernel) v34359733246 v34359733247
theorem v8589933311 : checked 32 8589933311 = true := join 32 8589933311 (by decide +kernel) v17179866622 v17179866623
theorem v4294966655 : checked 31 4294966655 = true := join 31 4294966655 (by decide +kernel) v8589933310 v8589933311
theorem v2147483327 : checked 30 2147483327 = true := join 30 2147483327 (by decide +kernel) v4294966654 v4294966655
theorem v1073741663 : checked 29 1073741663 = true := join 29 1073741663 (by decide +kernel) v2147483326 v2147483327
theorem v536870831 : checked 28 536870831 = true := join 28 536870831 (by decide +kernel) v1073741662 v1073741663
theorem v268435415 : checked 27 268435415 = true := join 27 268435415 (by decide +kernel) v536870830 v536870831
theorem v134217707 : checked 26 134217707 = true := join 26 134217707 (by decide +kernel) v268435414 v268435415
theorem v67108853 : checked 25 67108853 = true := join 25 67108853 (by decide +kernel) v134217706 v134217707
theorem v33554426 : checked 24 33554426 = true := join 24 33554426 (by decide +kernel) v67108852 v67108853
theorem v134217708 : checked 26 134217708 = true := by decide +kernel
theorem v268435418 : checked 27 268435418 = true := by decide +kernel
theorem v536870838 : checked 28 536870838 = true := by decide +kernel
theorem v1073741678 : checked 29 1073741678 = true := by decide +kernel
theorem v2147483358 : checked 30 2147483358 = true := by decide +kernel
theorem v4294966718 : checked 31 4294966718 = true := by decide +kernel
theorem v8589933438 : checked 32 8589933438 = true := by decide +kernel
theorem v17179866878 : checked 33 17179866878 = true := by decide +kernel
theorem v34359733758 : checked 34 34359733758 = true := by decide +kernel
theorem v68719467518 : checked 35 68719467518 = true := by decide +kernel
theorem v137438935038 : checked 36 137438935038 = true := by decide +kernel
theorem v274877870078 : checked 37 274877870078 = true := by decide +kernel
theorem v549755740158 : checked 38 549755740158 = true := by decide +kernel
theorem v1099511480318 : checked 39 1099511480318 = true := by decide +kernel
theorem v2199022960638 : checked 40 2199022960638 = true := by decide +kernel
theorem v4398045921278 : checked 41 4398045921278 = true := by decide +kernel
theorem v8796091842558 : checked 42 8796091842558 = true := by decide +kernel
theorem v8796091842559 : checked 42 8796091842559 = true := by decide +kernel
theorem v4398045921279 : checked 41 4398045921279 = true := join 41 4398045921279 (by decide +kernel) v8796091842558 v8796091842559
theorem v2199022960639 : checked 40 2199022960639 = true := join 40 2199022960639 (by decide +kernel) v4398045921278 v4398045921279
theorem v1099511480319 : checked 39 1099511480319 = true := join 39 1099511480319 (by decide +kernel) v2199022960638 v2199022960639
theorem v549755740159 : checked 38 549755740159 = true := join 38 549755740159 (by decide +kernel) v1099511480318 v1099511480319
theorem v274877870079 : checked 37 274877870079 = true := join 37 274877870079 (by decide +kernel) v549755740158 v549755740159
theorem v137438935039 : checked 36 137438935039 = true := join 36 137438935039 (by decide +kernel) v274877870078 v274877870079
theorem v68719467519 : checked 35 68719467519 = true := join 35 68719467519 (by decide +kernel) v137438935038 v137438935039
theorem v34359733759 : checked 34 34359733759 = true := join 34 34359733759 (by decide +kernel) v68719467518 v68719467519
theorem v17179866879 : checked 33 17179866879 = true := join 33 17179866879 (by decide +kernel) v34359733758 v34359733759
theorem v8589933439 : checked 32 8589933439 = true := join 32 8589933439 (by decide +kernel) v17179866878 v17179866879
theorem v4294966719 : checked 31 4294966719 = true := join 31 4294966719 (by decide +kernel) v8589933438 v8589933439
theorem v2147483359 : checked 30 2147483359 = true := join 30 2147483359 (by decide +kernel) v4294966718 v4294966719
theorem v1073741679 : checked 29 1073741679 = true := join 29 1073741679 (by decide +kernel) v2147483358 v2147483359
theorem v536870839 : checked 28 536870839 = true := join 28 536870839 (by decide +kernel) v1073741678 v1073741679
theorem v268435419 : checked 27 268435419 = true := join 27 268435419 (by decide +kernel) v536870838 v536870839
theorem v134217709 : checked 26 134217709 = true := join 26 134217709 (by decide +kernel) v268435418 v268435419
theorem v67108854 : checked 25 67108854 = true := join 25 67108854 (by decide +kernel) v134217708 v134217709

end Erdos789
