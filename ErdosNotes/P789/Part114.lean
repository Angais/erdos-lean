import ErdosNotes.P789.Input

set_option maxRecDepth 8192
set_option maxHeartbeats 0
namespace Erdos789

theorem v8176 : checked 12 8176 = true := by decide +kernel
theorem v16354 : checked 13 16354 = true := by decide +kernel
theorem v32710 : checked 14 32710 = true := by decide +kernel
theorem v65422 : checked 15 65422 = true := by decide +kernel
theorem v130846 : checked 16 130846 = true := by decide +kernel
theorem v261694 : checked 17 261694 = true := by decide +kernel
theorem v523390 : checked 18 523390 = true := by decide +kernel
theorem v523391 : checked 18 523391 = true := by decide +kernel
theorem v261695 : checked 17 261695 = true := join 17 261695 (by decide +kernel) v523390 v523391
theorem v130847 : checked 16 130847 = true := join 16 130847 (by decide +kernel) v261694 v261695
theorem v65423 : checked 15 65423 = true := join 15 65423 (by decide +kernel) v130846 v130847
theorem v32711 : checked 14 32711 = true := join 14 32711 (by decide +kernel) v65422 v65423
theorem v16355 : checked 13 16355 = true := join 13 16355 (by decide +kernel) v32710 v32711
theorem v8177 : checked 12 8177 = true := join 12 8177 (by decide +kernel) v16354 v16355
theorem v4088 : checked 11 4088 = true := join 11 4088 (by decide +kernel) v8176 v8177
theorem v8178 : checked 12 8178 = true := by decide +kernel
theorem v16358 : checked 13 16358 = true := by decide +kernel
theorem v32718 : checked 14 32718 = true := by decide +kernel
theorem v65438 : checked 15 65438 = true := by decide +kernel
theorem v130878 : checked 16 130878 = true := by decide +kernel
theorem v261758 : checked 17 261758 = true := by decide +kernel
theorem v523518 : checked 18 523518 = true := by decide +kernel
theorem v1047038 : checked 19 1047038 = true := by decide +kernel
theorem v2094078 : checked 20 2094078 = true := by decide +kernel
theorem v4188158 : checked 21 4188158 = true := by decide +kernel
theorem v8376318 : checked 22 8376318 = true := by decide +kernel
theorem v16752638 : checked 23 16752638 = true := by decide +kernel
theorem v33505278 : checked 24 33505278 = true := by decide +kernel
theorem v67010558 : checked 25 67010558 = true := by decide +kernel
theorem v134021118 : checked 26 134021118 = true := by decide +kernel
theorem v268042238 : checked 27 268042238 = true := by decide +kernel
theorem v536084478 : checked 28 536084478 = true := by decide +kernel
theorem v1072168958 : checked 29 1072168958 = true := by decide +kernel
theorem v2144337918 : checked 30 2144337918 = true := by decide +kernel
theorem v4288675838 : checked 31 4288675838 = true := by decide +kernel
theorem v8577351678 : checked 32 8577351678 = true := by decide +kernel
theorem v17154703358 : checked 33 17154703358 = true := by decide +kernel
theorem v34309406718 : checked 34 34309406718 = true := by decide +kernel
theorem v68618813438 : checked 35 68618813438 = true := by decide +kernel
theorem v137237626878 : checked 36 137237626878 = true := by decide +kernel
theorem v274475253758 : checked 37 274475253758 = true := by decide +kernel
theorem v548950507518 : checked 38 548950507518 = true := by decide +kernel
theorem v1097901015038 : checked 39 1097901015038 = true := by decide +kernel
theorem v2195802030078 : checked 40 2195802030078 = true := by decide +kernel
theorem v4391604060158 : checked 41 4391604060158 = true := by decide +kernel
theorem v8783208120318 : checked 42 8783208120318 = true := by decide +kernel
theorem v8783208120319 : checked 42 8783208120319 = true := by decide +kernel
theorem v4391604060159 : checked 41 4391604060159 = true := join 41 4391604060159 (by decide +kernel) v8783208120318 v8783208120319
theorem v2195802030079 : checked 40 2195802030079 = true := join 40 2195802030079 (by decide +kernel) v4391604060158 v4391604060159
theorem v1097901015039 : checked 39 1097901015039 = true := join 39 1097901015039 (by decide +kernel) v2195802030078 v2195802030079
theorem v548950507519 : checked 38 548950507519 = true := join 38 548950507519 (by decide +kernel) v1097901015038 v1097901015039
theorem v274475253759 : checked 37 274475253759 = true := join 37 274475253759 (by decide +kernel) v548950507518 v548950507519
theorem v137237626879 : checked 36 137237626879 = true := join 36 137237626879 (by decide +kernel) v274475253758 v274475253759
theorem v68618813439 : checked 35 68618813439 = true := join 35 68618813439 (by decide +kernel) v137237626878 v137237626879
theorem v34309406719 : checked 34 34309406719 = true := join 34 34309406719 (by decide +kernel) v68618813438 v68618813439
theorem v17154703359 : checked 33 17154703359 = true := join 33 17154703359 (by decide +kernel) v34309406718 v34309406719
theorem v8577351679 : checked 32 8577351679 = true := join 32 8577351679 (by decide +kernel) v17154703358 v17154703359
theorem v4288675839 : checked 31 4288675839 = true := join 31 4288675839 (by decide +kernel) v8577351678 v8577351679
theorem v2144337919 : checked 30 2144337919 = true := join 30 2144337919 (by decide +kernel) v4288675838 v4288675839
theorem v1072168959 : checked 29 1072168959 = true := join 29 1072168959 (by decide +kernel) v2144337918 v2144337919
theorem v536084479 : checked 28 536084479 = true := join 28 536084479 (by decide +kernel) v1072168958 v1072168959
theorem v268042239 : checked 27 268042239 = true := join 27 268042239 (by decide +kernel) v536084478 v536084479
theorem v134021119 : checked 26 134021119 = true := join 26 134021119 (by decide +kernel) v268042238 v268042239
theorem v67010559 : checked 25 67010559 = true := join 25 67010559 (by decide +kernel) v134021118 v134021119
theorem v33505279 : checked 24 33505279 = true := join 24 33505279 (by decide +kernel) v67010558 v67010559
theorem v16752639 : checked 23 16752639 = true := join 23 16752639 (by decide +kernel) v33505278 v33505279
theorem v8376319 : checked 22 8376319 = true := join 22 8376319 (by decide +kernel) v16752638 v16752639
theorem v4188159 : checked 21 4188159 = true := join 21 4188159 (by decide +kernel) v8376318 v8376319
theorem v2094079 : checked 20 2094079 = true := join 20 2094079 (by decide +kernel) v4188158 v4188159
theorem v1047039 : checked 19 1047039 = true := join 19 1047039 (by decide +kernel) v2094078 v2094079
theorem v523519 : checked 18 523519 = true := join 18 523519 (by decide +kernel) v1047038 v1047039
theorem v261759 : checked 17 261759 = true := join 17 261759 (by decide +kernel) v523518 v523519
theorem v130879 : checked 16 130879 = true := join 16 130879 (by decide +kernel) v261758 v261759
theorem v65439 : checked 15 65439 = true := join 15 65439 (by decide +kernel) v130878 v130879
theorem v32719 : checked 14 32719 = true := join 14 32719 (by decide +kernel) v65438 v65439
theorem v16359 : checked 13 16359 = true := join 13 16359 (by decide +kernel) v32718 v32719
theorem v8179 : checked 12 8179 = true := join 12 8179 (by decide +kernel) v16358 v16359
theorem v4089 : checked 11 4089 = true := join 11 4089 (by decide +kernel) v8178 v8179
theorem v2044 : checked 10 2044 = true := join 10 2044 (by decide +kernel) v4088 v4089
theorem v8180 : checked 12 8180 = true := by decide +kernel
theorem v16362 : checked 13 16362 = true := by decide +kernel
theorem v65452 : checked 15 65452 = true := by decide +kernel
theorem v65453 : checked 15 65453 = true := by decide +kernel
theorem v32726 : checked 14 32726 = true := join 14 32726 (by decide +kernel) v65452 v65453
theorem v65454 : checked 15 65454 = true := by decide +kernel
theorem v130910 : checked 16 130910 = true := by decide +kernel
theorem v261822 : checked 17 261822 = true := by decide +kernel
theorem v523646 : checked 18 523646 = true := by decide +kernel
theorem v1047294 : checked 19 1047294 = true := by decide +kernel
theorem v2094590 : checked 20 2094590 = true := by decide +kernel
theorem v4189182 : checked 21 4189182 = true := by decide +kernel
theorem v8378366 : checked 22 8378366 = true := by decide +kernel
theorem v16756734 : checked 23 16756734 = true := by decide +kernel
theorem v33513470 : checked 24 33513470 = true := by decide +kernel
theorem v67026942 : checked 25 67026942 = true := by decide +kernel
theorem v134053886 : checked 26 134053886 = true := by decide +kernel
theorem v268107774 : checked 27 268107774 = true := by decide +kernel
theorem v536215550 : checked 28 536215550 = true := by decide +kernel
theorem v1072431102 : checked 29 1072431102 = true := by decide +kernel
theorem v2144862206 : checked 30 2144862206 = true := by decide +kernel
theorem v4289724414 : checked 31 4289724414 = true := by decide +kernel
theorem v8579448830 : checked 32 8579448830 = true := by decide +kernel
theorem v17158897662 : checked 33 17158897662 = true := by decide +kernel
theorem v34317795326 : checked 34 34317795326 = true := by decide +kernel
theorem v68635590654 : checked 35 68635590654 = true := by decide +kernel
theorem v137271181310 : checked 36 137271181310 = true := by decide +kernel
theorem v274542362622 : checked 37 274542362622 = true := by decide +kernel
theorem v549084725246 : checked 38 549084725246 = true := by decide +kernel
theorem v1098169450494 : checked 39 1098169450494 = true := by decide +kernel
theorem v2196338900990 : checked 40 2196338900990 = true := by decide +kernel
theorem v4392677801982 : checked 41 4392677801982 = true := by decide +kernel
theorem v8785355603966 : checked 42 8785355603966 = true := by decide +kernel
theorem v8785355603967 : checked 42 8785355603967 = true := by decide +kernel
theorem v4392677801983 : checked 41 4392677801983 = true := join 41 4392677801983 (by decide +kernel) v8785355603966 v8785355603967
theorem v2196338900991 : checked 40 2196338900991 = true := join 40 2196338900991 (by decide +kernel) v4392677801982 v4392677801983
theorem v1098169450495 : checked 39 1098169450495 = true := join 39 1098169450495 (by decide +kernel) v2196338900990 v2196338900991
theorem v549084725247 : checked 38 549084725247 = true := join 38 549084725247 (by decide +kernel) v1098169450494 v1098169450495
theorem v274542362623 : checked 37 274542362623 = true := join 37 274542362623 (by decide +kernel) v549084725246 v549084725247
theorem v137271181311 : checked 36 137271181311 = true := join 36 137271181311 (by decide +kernel) v274542362622 v274542362623
theorem v68635590655 : checked 35 68635590655 = true := join 35 68635590655 (by decide +kernel) v137271181310 v137271181311
theorem v34317795327 : checked 34 34317795327 = true := join 34 34317795327 (by decide +kernel) v68635590654 v68635590655
theorem v17158897663 : checked 33 17158897663 = true := join 33 17158897663 (by decide +kernel) v34317795326 v34317795327
theorem v8579448831 : checked 32 8579448831 = true := join 32 8579448831 (by decide +kernel) v17158897662 v17158897663
theorem v4289724415 : checked 31 4289724415 = true := join 31 4289724415 (by decide +kernel) v8579448830 v8579448831
theorem v2144862207 : checked 30 2144862207 = true := join 30 2144862207 (by decide +kernel) v4289724414 v4289724415
theorem v1072431103 : checked 29 1072431103 = true := join 29 1072431103 (by decide +kernel) v2144862206 v2144862207
theorem v536215551 : checked 28 536215551 = true := join 28 536215551 (by decide +kernel) v1072431102 v1072431103
theorem v268107775 : checked 27 268107775 = true := join 27 268107775 (by decide +kernel) v536215550 v536215551
theorem v134053887 : checked 26 134053887 = true := join 26 134053887 (by decide +kernel) v268107774 v268107775
theorem v67026943 : checked 25 67026943 = true := join 25 67026943 (by decide +kernel) v134053886 v134053887
theorem v33513471 : checked 24 33513471 = true := join 24 33513471 (by decide +kernel) v67026942 v67026943
theorem v16756735 : checked 23 16756735 = true := join 23 16756735 (by decide +kernel) v33513470 v33513471
theorem v8378367 : checked 22 8378367 = true := join 22 8378367 (by decide +kernel) v16756734 v16756735
theorem v4189183 : checked 21 4189183 = true := join 21 4189183 (by decide +kernel) v8378366 v8378367
theorem v2094591 : checked 20 2094591 = true := join 20 2094591 (by decide +kernel) v4189182 v4189183
theorem v1047295 : checked 19 1047295 = true := join 19 1047295 (by decide +kernel) v2094590 v2094591
theorem v523647 : checked 18 523647 = true := join 18 523647 (by decide +kernel) v1047294 v1047295
theorem v261823 : checked 17 261823 = true := join 17 261823 (by decide +kernel) v523646 v523647
theorem v130911 : checked 16 130911 = true := join 16 130911 (by decide +kernel) v261822 v261823
theorem v65455 : checked 15 65455 = true := join 15 65455 (by decide +kernel) v130910 v130911
theorem v32727 : checked 14 32727 = true := join 14 32727 (by decide +kernel) v65454 v65455
theorem v16363 : checked 13 16363 = true := join 13 16363 (by decide +kernel) v32726 v32727
theorem v8181 : checked 12 8181 = true := join 12 8181 (by decide +kernel) v16362 v16363
theorem v4090 : checked 11 4090 = true := join 11 4090 (by decide +kernel) v8180 v8181
theorem v32728 : checked 14 32728 = true := by decide +kernel
theorem v65458 : checked 15 65458 = true := by decide +kernel
theorem v65459 : checked 15 65459 = true := by decide +kernel
theorem v32729 : checked 14 32729 = true := join 14 32729 (by decide +kernel) v65458 v65459
theorem v16364 : checked 13 16364 = true := join 13 16364 (by decide +kernel) v32728 v32729
theorem v32730 : checked 14 32730 = true := by decide +kernel
theorem v65462 : checked 15 65462 = true := by decide +kernel
theorem v130926 : checked 16 130926 = true := by decide +kernel
theorem v261854 : checked 17 261854 = true := by decide +kernel
theorem v523710 : checked 18 523710 = true := by decide +kernel
theorem v1047422 : checked 19 1047422 = true := by decide +kernel
theorem v2094846 : checked 20 2094846 = true := by decide +kernel
theorem v4189694 : checked 21 4189694 = true := by decide +kernel
theorem v8379390 : checked 22 8379390 = true := by decide +kernel
theorem v16758782 : checked 23 16758782 = true := by decide +kernel
theorem v33517566 : checked 24 33517566 = true := by decide +kernel
theorem v67035134 : checked 25 67035134 = true := by decide +kernel
theorem v134070270 : checked 26 134070270 = true := by decide +kernel
theorem v268140542 : checked 27 268140542 = true := by decide +kernel
theorem v536281086 : checked 28 536281086 = true := by decide +kernel
theorem v1072562174 : checked 29 1072562174 = true := by decide +kernel
theorem v2145124350 : checked 30 2145124350 = true := by decide +kernel
theorem v4290248702 : checked 31 4290248702 = true := by decide +kernel
theorem v8580497406 : checked 32 8580497406 = true := by decide +kernel
theorem v17160994814 : checked 33 17160994814 = true := by decide +kernel
theorem v34321989630 : checked 34 34321989630 = true := by decide +kernel
theorem v68643979262 : checked 35 68643979262 = true := by decide +kernel
theorem v137287958526 : checked 36 137287958526 = true := by decide +kernel
theorem v274575917054 : checked 37 274575917054 = true := by decide +kernel
theorem v549151834110 : checked 38 549151834110 = true := by decide +kernel
theorem v1098303668222 : checked 39 1098303668222 = true := by decide +kernel
theorem v2196607336446 : checked 40 2196607336446 = true := by decide +kernel
theorem v4393214672894 : checked 41 4393214672894 = true := by decide +kernel
theorem v4393214672895 : checked 41 4393214672895 = true := by decide +kernel
theorem v2196607336447 : checked 40 2196607336447 = true := join 40 2196607336447 (by decide +kernel) v4393214672894 v4393214672895
theorem v1098303668223 : checked 39 1098303668223 = true := join 39 1098303668223 (by decide +kernel) v2196607336446 v2196607336447
theorem v549151834111 : checked 38 549151834111 = true := join 38 549151834111 (by decide +kernel) v1098303668222 v1098303668223
theorem v274575917055 : checked 37 274575917055 = true := join 37 274575917055 (by decide +kernel) v549151834110 v549151834111
theorem v137287958527 : checked 36 137287958527 = true := join 36 137287958527 (by decide +kernel) v274575917054 v274575917055
theorem v68643979263 : checked 35 68643979263 = true := join 35 68643979263 (by decide +kernel) v137287958526 v137287958527
theorem v34321989631 : checked 34 34321989631 = true := join 34 34321989631 (by decide +kernel) v68643979262 v68643979263
theorem v17160994815 : checked 33 17160994815 = true := join 33 17160994815 (by decide +kernel) v34321989630 v34321989631
theorem v8580497407 : checked 32 8580497407 = true := join 32 8580497407 (by decide +kernel) v17160994814 v17160994815
theorem v4290248703 : checked 31 4290248703 = true := join 31 4290248703 (by decide +kernel) v8580497406 v8580497407
theorem v2145124351 : checked 30 2145124351 = true := join 30 2145124351 (by decide +kernel) v4290248702 v4290248703
theorem v1072562175 : checked 29 1072562175 = true := join 29 1072562175 (by decide +kernel) v2145124350 v2145124351
theorem v536281087 : checked 28 536281087 = true := join 28 536281087 (by decide +kernel) v1072562174 v1072562175
theorem v268140543 : checked 27 268140543 = true := join 27 268140543 (by decide +kernel) v536281086 v536281087
theorem v134070271 : checked 26 134070271 = true := join 26 134070271 (by decide +kernel) v268140542 v268140543
theorem v67035135 : checked 25 67035135 = true := join 25 67035135 (by decide +kernel) v134070270 v134070271
theorem v33517567 : checked 24 33517567 = true := join 24 33517567 (by decide +kernel) v67035134 v67035135
theorem v16758783 : checked 23 16758783 = true := join 23 16758783 (by decide +kernel) v33517566 v33517567
theorem v8379391 : checked 22 8379391 = true := join 22 8379391 (by decide +kernel) v16758782 v16758783
theorem v4189695 : checked 21 4189695 = true := join 21 4189695 (by decide +kernel) v8379390 v8379391
theorem v2094847 : checked 20 2094847 = true := join 20 2094847 (by decide +kernel) v4189694 v4189695
theorem v1047423 : checked 19 1047423 = true := join 19 1047423 (by decide +kernel) v2094846 v2094847
theorem v523711 : checked 18 523711 = true := join 18 523711 (by decide +kernel) v1047422 v1047423
theorem v261855 : checked 17 261855 = true := join 17 261855 (by decide +kernel) v523710 v523711
theorem v130927 : checked 16 130927 = true := join 16 130927 (by decide +kernel) v261854 v261855
theorem v65463 : checked 15 65463 = true := join 15 65463 (by decide +kernel) v130926 v130927
theorem v32731 : checked 14 32731 = true := join 14 32731 (by decide +kernel) v65462 v65463
theorem v16365 : checked 13 16365 = true := join 13 16365 (by decide +kernel) v32730 v32731
theorem v8182 : checked 12 8182 = true := join 12 8182 (by decide +kernel) v16364 v16365

end Erdos789
