import ErdosNotes.P789.Input

set_option maxRecDepth 8192
set_option maxHeartbeats 0
namespace Erdos789

theorem v2032 : checked 10 2032 = true := by decide +kernel
theorem v4066 : checked 11 4066 = true := by decide +kernel
theorem v8134 : checked 12 8134 = true := by decide +kernel
theorem v16270 : checked 13 16270 = true := by decide +kernel
theorem v32542 : checked 14 32542 = true := by decide +kernel
theorem v65086 : checked 15 65086 = true := by decide +kernel
theorem v130174 : checked 16 130174 = true := by decide +kernel
theorem v260350 : checked 17 260350 = true := by decide +kernel
theorem v520702 : checked 18 520702 = true := by decide +kernel
theorem v1041406 : checked 19 1041406 = true := by decide +kernel
theorem v2082814 : checked 20 2082814 = true := by decide +kernel
theorem v4165630 : checked 21 4165630 = true := by decide +kernel
theorem v8331262 : checked 22 8331262 = true := by decide +kernel
theorem v8331263 : checked 22 8331263 = true := by decide +kernel
theorem v4165631 : checked 21 4165631 = true := join 21 4165631 (by decide +kernel) v8331262 v8331263
theorem v2082815 : checked 20 2082815 = true := join 20 2082815 (by decide +kernel) v4165630 v4165631
theorem v1041407 : checked 19 1041407 = true := join 19 1041407 (by decide +kernel) v2082814 v2082815
theorem v520703 : checked 18 520703 = true := join 18 520703 (by decide +kernel) v1041406 v1041407
theorem v260351 : checked 17 260351 = true := join 17 260351 (by decide +kernel) v520702 v520703
theorem v130175 : checked 16 130175 = true := join 16 130175 (by decide +kernel) v260350 v260351
theorem v65087 : checked 15 65087 = true := join 15 65087 (by decide +kernel) v130174 v130175
theorem v32543 : checked 14 32543 = true := join 14 32543 (by decide +kernel) v65086 v65087
theorem v16271 : checked 13 16271 = true := join 13 16271 (by decide +kernel) v32542 v32543
theorem v8135 : checked 12 8135 = true := join 12 8135 (by decide +kernel) v16270 v16271
theorem v4067 : checked 11 4067 = true := join 11 4067 (by decide +kernel) v8134 v8135
theorem v2033 : checked 10 2033 = true := join 10 2033 (by decide +kernel) v4066 v4067
theorem v1016 : checked 9 1016 = true := join 9 1016 (by decide +kernel) v2032 v2033
theorem v4068 : checked 11 4068 = true := by decide +kernel
theorem v8138 : checked 12 8138 = true := by decide +kernel
theorem v16278 : checked 13 16278 = true := by decide +kernel
theorem v32558 : checked 14 32558 = true := by decide +kernel
theorem v65118 : checked 15 65118 = true := by decide +kernel
theorem v130238 : checked 16 130238 = true := by decide +kernel
theorem v260478 : checked 17 260478 = true := by decide +kernel
theorem v260479 : checked 17 260479 = true := by decide +kernel
theorem v130239 : checked 16 130239 = true := join 16 130239 (by decide +kernel) v260478 v260479
theorem v65119 : checked 15 65119 = true := join 15 65119 (by decide +kernel) v130238 v130239
theorem v32559 : checked 14 32559 = true := join 14 32559 (by decide +kernel) v65118 v65119
theorem v16279 : checked 13 16279 = true := join 13 16279 (by decide +kernel) v32558 v32559
theorem v8139 : checked 12 8139 = true := join 12 8139 (by decide +kernel) v16278 v16279
theorem v4069 : checked 11 4069 = true := join 11 4069 (by decide +kernel) v8138 v8139
theorem v2034 : checked 10 2034 = true := join 10 2034 (by decide +kernel) v4068 v4069
theorem v8140 : checked 12 8140 = true := by decide +kernel
theorem v16282 : checked 13 16282 = true := by decide +kernel
theorem v32566 : checked 14 32566 = true := by decide +kernel
theorem v65134 : checked 15 65134 = true := by decide +kernel
theorem v130270 : checked 16 130270 = true := by decide +kernel
theorem v260542 : checked 17 260542 = true := by decide +kernel
theorem v521086 : checked 18 521086 = true := by decide +kernel
theorem v1042174 : checked 19 1042174 = true := by decide +kernel
theorem v1042175 : checked 19 1042175 = true := by decide +kernel
theorem v521087 : checked 18 521087 = true := join 18 521087 (by decide +kernel) v1042174 v1042175
theorem v260543 : checked 17 260543 = true := join 17 260543 (by decide +kernel) v521086 v521087
theorem v130271 : checked 16 130271 = true := join 16 130271 (by decide +kernel) v260542 v260543
theorem v65135 : checked 15 65135 = true := join 15 65135 (by decide +kernel) v130270 v130271
theorem v32567 : checked 14 32567 = true := join 14 32567 (by decide +kernel) v65134 v65135
theorem v16283 : checked 13 16283 = true := join 13 16283 (by decide +kernel) v32566 v32567
theorem v8141 : checked 12 8141 = true := join 12 8141 (by decide +kernel) v16282 v16283
theorem v4070 : checked 11 4070 = true := join 11 4070 (by decide +kernel) v8140 v8141
theorem v16284 : checked 13 16284 = true := by decide +kernel
theorem v32570 : checked 14 32570 = true := by decide +kernel
theorem v65142 : checked 15 65142 = true := by decide +kernel
theorem v130286 : checked 16 130286 = true := by decide +kernel
theorem v130287 : checked 16 130287 = true := by decide +kernel
theorem v65143 : checked 15 65143 = true := join 15 65143 (by decide +kernel) v130286 v130287
theorem v32571 : checked 14 32571 = true := join 14 32571 (by decide +kernel) v65142 v65143
theorem v16285 : checked 13 16285 = true := join 13 16285 (by decide +kernel) v32570 v32571
theorem v8142 : checked 12 8142 = true := join 12 8142 (by decide +kernel) v16284 v16285
theorem v32572 : checked 14 32572 = true := by decide +kernel
theorem v65146 : checked 15 65146 = true := by decide +kernel
theorem v130294 : checked 16 130294 = true := by decide +kernel
theorem v260590 : checked 17 260590 = true := by decide +kernel
theorem v521182 : checked 18 521182 = true := by decide +kernel
theorem v521183 : checked 18 521183 = true := by decide +kernel
theorem v260591 : checked 17 260591 = true := join 17 260591 (by decide +kernel) v521182 v521183
theorem v130295 : checked 16 130295 = true := join 16 130295 (by decide +kernel) v260590 v260591
theorem v65147 : checked 15 65147 = true := join 15 65147 (by decide +kernel) v130294 v130295
theorem v32573 : checked 14 32573 = true := join 14 32573 (by decide +kernel) v65146 v65147
theorem v16286 : checked 13 16286 = true := join 13 16286 (by decide +kernel) v32572 v32573
theorem v65148 : checked 15 65148 = true := by decide +kernel
theorem v130298 : checked 16 130298 = true := by decide +kernel
theorem v260598 : checked 17 260598 = true := by decide +kernel
theorem v521198 : checked 18 521198 = true := by decide +kernel
theorem v521199 : checked 18 521199 = true := by decide +kernel
theorem v260599 : checked 17 260599 = true := join 17 260599 (by decide +kernel) v521198 v521199
theorem v130299 : checked 16 130299 = true := join 16 130299 (by decide +kernel) v260598 v260599
theorem v65149 : checked 15 65149 = true := join 15 65149 (by decide +kernel) v130298 v130299
theorem v32574 : checked 14 32574 = true := join 14 32574 (by decide +kernel) v65148 v65149
theorem v130300 : checked 16 130300 = true := by decide +kernel
theorem v130301 : checked 16 130301 = true := by decide +kernel
theorem v65150 : checked 15 65150 = true := join 15 65150 (by decide +kernel) v130300 v130301
theorem v130302 : checked 16 130302 = true := by decide +kernel
theorem v521212 : checked 18 521212 = true := by decide +kernel
theorem v1042426 : checked 19 1042426 = true := by decide +kernel
theorem v2084854 : checked 20 2084854 = true := by decide +kernel
theorem v4169710 : checked 21 4169710 = true := by decide +kernel
theorem v8339422 : checked 22 8339422 = true := by decide +kernel
theorem v16678846 : checked 23 16678846 = true := by decide +kernel
theorem v33357694 : checked 24 33357694 = true := by decide +kernel
theorem v66715390 : checked 25 66715390 = true := by decide +kernel
theorem v133430782 : checked 26 133430782 = true := by decide +kernel
theorem v133430783 : checked 26 133430783 = true := by decide +kernel
theorem v66715391 : checked 25 66715391 = true := join 25 66715391 (by decide +kernel) v133430782 v133430783
theorem v33357695 : checked 24 33357695 = true := join 24 33357695 (by decide +kernel) v66715390 v66715391
theorem v16678847 : checked 23 16678847 = true := join 23 16678847 (by decide +kernel) v33357694 v33357695
theorem v8339423 : checked 22 8339423 = true := join 22 8339423 (by decide +kernel) v16678846 v16678847
theorem v4169711 : checked 21 4169711 = true := join 21 4169711 (by decide +kernel) v8339422 v8339423
theorem v2084855 : checked 20 2084855 = true := join 20 2084855 (by decide +kernel) v4169710 v4169711
theorem v1042427 : checked 19 1042427 = true := join 19 1042427 (by decide +kernel) v2084854 v2084855
theorem v521213 : checked 18 521213 = true := join 18 521213 (by decide +kernel) v1042426 v1042427
theorem v260606 : checked 17 260606 = true := join 17 260606 (by decide +kernel) v521212 v521213
theorem v1042428 : checked 19 1042428 = true := by decide +kernel
theorem v2084858 : checked 20 2084858 = true := by decide +kernel
theorem v2084859 : checked 20 2084859 = true := by decide +kernel
theorem v1042429 : checked 19 1042429 = true := join 19 1042429 (by decide +kernel) v2084858 v2084859
theorem v521214 : checked 18 521214 = true := join 18 521214 (by decide +kernel) v1042428 v1042429
theorem v2084860 : checked 20 2084860 = true := by decide +kernel
theorem v4169722 : checked 21 4169722 = true := by decide +kernel
theorem v4169723 : checked 21 4169723 = true := by decide +kernel
theorem v2084861 : checked 20 2084861 = true := join 20 2084861 (by decide +kernel) v4169722 v4169723
theorem v1042430 : checked 19 1042430 = true := join 19 1042430 (by decide +kernel) v2084860 v2084861
theorem v2084862 : checked 20 2084862 = true := by decide +kernel
theorem v4169726 : checked 21 4169726 = true := by decide +kernel
theorem v8339454 : checked 22 8339454 = true := by decide +kernel
theorem v16678910 : checked 23 16678910 = true := by decide +kernel
theorem v33357822 : checked 24 33357822 = true := by decide +kernel
theorem v66715646 : checked 25 66715646 = true := by decide +kernel
theorem v133431294 : checked 26 133431294 = true := by decide +kernel
theorem v266862590 : checked 27 266862590 = true := by decide +kernel
theorem v533725182 : checked 28 533725182 = true := by decide +kernel
theorem v1067450366 : checked 29 1067450366 = true := by decide +kernel
theorem v2134900734 : checked 30 2134900734 = true := by decide +kernel
theorem v4269801470 : checked 31 4269801470 = true := by decide +kernel
theorem v8539602942 : checked 32 8539602942 = true := by decide +kernel
theorem v17079205886 : checked 33 17079205886 = true := by decide +kernel
theorem v34158411774 : checked 34 34158411774 = true := by decide +kernel
theorem v68316823550 : checked 35 68316823550 = true := by decide +kernel
theorem v136633647102 : checked 36 136633647102 = true := by decide +kernel
theorem v273267294206 : checked 37 273267294206 = true := by decide +kernel
theorem v546534588414 : checked 38 546534588414 = true := by decide +kernel
theorem v1093069176830 : checked 39 1093069176830 = true := by decide +kernel
theorem v2186138353662 : checked 40 2186138353662 = true := by decide +kernel
theorem v4372276707326 : checked 41 4372276707326 = true := by decide +kernel
theorem v8744553414654 : checked 42 8744553414654 = true := by decide +kernel
theorem v17489106829310 : checked 43 17489106829310 = true := by decide +kernel
theorem v34978213658622 : checked 44 34978213658622 = true := by decide +kernel
theorem v69956427317246 : checked 45 69956427317246 = true := by decide +kernel
theorem v69956427317247 : checked 45 69956427317247 = true := by decide +kernel
theorem v34978213658623 : checked 44 34978213658623 = true := join 44 34978213658623 (by decide +kernel) v69956427317246 v69956427317247
theorem v17489106829311 : checked 43 17489106829311 = true := join 43 17489106829311 (by decide +kernel) v34978213658622 v34978213658623
theorem v8744553414655 : checked 42 8744553414655 = true := join 42 8744553414655 (by decide +kernel) v17489106829310 v17489106829311
theorem v4372276707327 : checked 41 4372276707327 = true := join 41 4372276707327 (by decide +kernel) v8744553414654 v8744553414655
theorem v2186138353663 : checked 40 2186138353663 = true := join 40 2186138353663 (by decide +kernel) v4372276707326 v4372276707327
theorem v1093069176831 : checked 39 1093069176831 = true := join 39 1093069176831 (by decide +kernel) v2186138353662 v2186138353663
theorem v546534588415 : checked 38 546534588415 = true := join 38 546534588415 (by decide +kernel) v1093069176830 v1093069176831
theorem v273267294207 : checked 37 273267294207 = true := join 37 273267294207 (by decide +kernel) v546534588414 v546534588415
theorem v136633647103 : checked 36 136633647103 = true := join 36 136633647103 (by decide +kernel) v273267294206 v273267294207
theorem v68316823551 : checked 35 68316823551 = true := join 35 68316823551 (by decide +kernel) v136633647102 v136633647103
theorem v34158411775 : checked 34 34158411775 = true := join 34 34158411775 (by decide +kernel) v68316823550 v68316823551
theorem v17079205887 : checked 33 17079205887 = true := join 33 17079205887 (by decide +kernel) v34158411774 v34158411775
theorem v8539602943 : checked 32 8539602943 = true := join 32 8539602943 (by decide +kernel) v17079205886 v17079205887
theorem v4269801471 : checked 31 4269801471 = true := join 31 4269801471 (by decide +kernel) v8539602942 v8539602943
theorem v2134900735 : checked 30 2134900735 = true := join 30 2134900735 (by decide +kernel) v4269801470 v4269801471
theorem v1067450367 : checked 29 1067450367 = true := join 29 1067450367 (by decide +kernel) v2134900734 v2134900735
theorem v533725183 : checked 28 533725183 = true := join 28 533725183 (by decide +kernel) v1067450366 v1067450367
theorem v266862591 : checked 27 266862591 = true := join 27 266862591 (by decide +kernel) v533725182 v533725183
theorem v133431295 : checked 26 133431295 = true := join 26 133431295 (by decide +kernel) v266862590 v266862591
theorem v66715647 : checked 25 66715647 = true := join 25 66715647 (by decide +kernel) v133431294 v133431295
theorem v33357823 : checked 24 33357823 = true := join 24 33357823 (by decide +kernel) v66715646 v66715647
theorem v16678911 : checked 23 16678911 = true := join 23 16678911 (by decide +kernel) v33357822 v33357823
theorem v8339455 : checked 22 8339455 = true := join 22 8339455 (by decide +kernel) v16678910 v16678911
theorem v4169727 : checked 21 4169727 = true := join 21 4169727 (by decide +kernel) v8339454 v8339455
theorem v2084863 : checked 20 2084863 = true := join 20 2084863 (by decide +kernel) v4169726 v4169727
theorem v1042431 : checked 19 1042431 = true := join 19 1042431 (by decide +kernel) v2084862 v2084863
theorem v521215 : checked 18 521215 = true := join 18 521215 (by decide +kernel) v1042430 v1042431
theorem v260607 : checked 17 260607 = true := join 17 260607 (by decide +kernel) v521214 v521215
theorem v130303 : checked 16 130303 = true := join 16 130303 (by decide +kernel) v260606 v260607
theorem v65151 : checked 15 65151 = true := join 15 65151 (by decide +kernel) v130302 v130303
theorem v32575 : checked 14 32575 = true := join 14 32575 (by decide +kernel) v65150 v65151
theorem v16287 : checked 13 16287 = true := join 13 16287 (by decide +kernel) v32574 v32575
theorem v8143 : checked 12 8143 = true := join 12 8143 (by decide +kernel) v16286 v16287
theorem v4071 : checked 11 4071 = true := join 11 4071 (by decide +kernel) v8142 v8143
theorem v2035 : checked 10 2035 = true := join 10 2035 (by decide +kernel) v4070 v4071
theorem v1017 : checked 9 1017 = true := join 9 1017 (by decide +kernel) v2034 v2035
theorem v508 : checked 8 508 = true := join 8 508 (by decide +kernel) v1016 v1017

end Erdos789
