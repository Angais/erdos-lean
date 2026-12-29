import ErdosNotes.P789.Input

set_option maxRecDepth 8192
set_option maxHeartbeats 0
namespace Erdos789

theorem v2008 : checked 10 2008 = true := by decide +kernel
theorem v4018 : checked 11 4018 = true := by decide +kernel
theorem v8038 : checked 12 8038 = true := by decide +kernel
theorem v16078 : checked 13 16078 = true := by decide +kernel
theorem v32158 : checked 14 32158 = true := by decide +kernel
theorem v64318 : checked 15 64318 = true := by decide +kernel
theorem v128638 : checked 16 128638 = true := by decide +kernel
theorem v257278 : checked 17 257278 = true := by decide +kernel
theorem v514558 : checked 18 514558 = true := by decide +kernel
theorem v1029118 : checked 19 1029118 = true := by decide +kernel
theorem v1029119 : checked 19 1029119 = true := by decide +kernel
theorem v514559 : checked 18 514559 = true := join 18 514559 (by decide +kernel) v1029118 v1029119
theorem v257279 : checked 17 257279 = true := join 17 257279 (by decide +kernel) v514558 v514559
theorem v128639 : checked 16 128639 = true := join 16 128639 (by decide +kernel) v257278 v257279
theorem v64319 : checked 15 64319 = true := join 15 64319 (by decide +kernel) v128638 v128639
theorem v32159 : checked 14 32159 = true := join 14 32159 (by decide +kernel) v64318 v64319
theorem v16079 : checked 13 16079 = true := join 13 16079 (by decide +kernel) v32158 v32159
theorem v8039 : checked 12 8039 = true := join 12 8039 (by decide +kernel) v16078 v16079
theorem v4019 : checked 11 4019 = true := join 11 4019 (by decide +kernel) v8038 v8039
theorem v2009 : checked 10 2009 = true := join 10 2009 (by decide +kernel) v4018 v4019
theorem v1004 : checked 9 1004 = true := join 9 1004 (by decide +kernel) v2008 v2009
theorem v4020 : checked 11 4020 = true := by decide +kernel
theorem v8042 : checked 12 8042 = true := by decide +kernel
theorem v16086 : checked 13 16086 = true := by decide +kernel
theorem v32174 : checked 14 32174 = true := by decide +kernel
theorem v64350 : checked 15 64350 = true := by decide +kernel
theorem v128702 : checked 16 128702 = true := by decide +kernel
theorem v257406 : checked 17 257406 = true := by decide +kernel
theorem v514814 : checked 18 514814 = true := by decide +kernel
theorem v1029630 : checked 19 1029630 = true := by decide +kernel
theorem v1029631 : checked 19 1029631 = true := by decide +kernel
theorem v514815 : checked 18 514815 = true := join 18 514815 (by decide +kernel) v1029630 v1029631
theorem v257407 : checked 17 257407 = true := join 17 257407 (by decide +kernel) v514814 v514815
theorem v128703 : checked 16 128703 = true := join 16 128703 (by decide +kernel) v257406 v257407
theorem v64351 : checked 15 64351 = true := join 15 64351 (by decide +kernel) v128702 v128703
theorem v32175 : checked 14 32175 = true := join 14 32175 (by decide +kernel) v64350 v64351
theorem v16087 : checked 13 16087 = true := join 13 16087 (by decide +kernel) v32174 v32175
theorem v8043 : checked 12 8043 = true := join 12 8043 (by decide +kernel) v16086 v16087
theorem v4021 : checked 11 4021 = true := join 11 4021 (by decide +kernel) v8042 v8043
theorem v2010 : checked 10 2010 = true := join 10 2010 (by decide +kernel) v4020 v4021
theorem v8044 : checked 12 8044 = true := by decide +kernel
theorem v16090 : checked 13 16090 = true := by decide +kernel
theorem v32182 : checked 14 32182 = true := by decide +kernel
theorem v64366 : checked 15 64366 = true := by decide +kernel
theorem v128734 : checked 16 128734 = true := by decide +kernel
theorem v257470 : checked 17 257470 = true := by decide +kernel
theorem v514942 : checked 18 514942 = true := by decide +kernel
theorem v1029886 : checked 19 1029886 = true := by decide +kernel
theorem v2059774 : checked 20 2059774 = true := by decide +kernel
theorem v2059775 : checked 20 2059775 = true := by decide +kernel
theorem v1029887 : checked 19 1029887 = true := join 19 1029887 (by decide +kernel) v2059774 v2059775
theorem v514943 : checked 18 514943 = true := join 18 514943 (by decide +kernel) v1029886 v1029887
theorem v257471 : checked 17 257471 = true := join 17 257471 (by decide +kernel) v514942 v514943
theorem v128735 : checked 16 128735 = true := join 16 128735 (by decide +kernel) v257470 v257471
theorem v64367 : checked 15 64367 = true := join 15 64367 (by decide +kernel) v128734 v128735
theorem v32183 : checked 14 32183 = true := join 14 32183 (by decide +kernel) v64366 v64367
theorem v16091 : checked 13 16091 = true := join 13 16091 (by decide +kernel) v32182 v32183
theorem v8045 : checked 12 8045 = true := join 12 8045 (by decide +kernel) v16090 v16091
theorem v4022 : checked 11 4022 = true := join 11 4022 (by decide +kernel) v8044 v8045
theorem v16092 : checked 13 16092 = true := by decide +kernel
theorem v32186 : checked 14 32186 = true := by decide +kernel
theorem v64374 : checked 15 64374 = true := by decide +kernel
theorem v128750 : checked 16 128750 = true := by decide +kernel
theorem v257502 : checked 17 257502 = true := by decide +kernel
theorem v515006 : checked 18 515006 = true := by decide +kernel
theorem v515007 : checked 18 515007 = true := by decide +kernel
theorem v257503 : checked 17 257503 = true := join 17 257503 (by decide +kernel) v515006 v515007
theorem v128751 : checked 16 128751 = true := join 16 128751 (by decide +kernel) v257502 v257503
theorem v64375 : checked 15 64375 = true := join 15 64375 (by decide +kernel) v128750 v128751
theorem v32187 : checked 14 32187 = true := join 14 32187 (by decide +kernel) v64374 v64375
theorem v16093 : checked 13 16093 = true := join 13 16093 (by decide +kernel) v32186 v32187
theorem v8046 : checked 12 8046 = true := join 12 8046 (by decide +kernel) v16092 v16093
theorem v32188 : checked 14 32188 = true := by decide +kernel
theorem v64378 : checked 15 64378 = true := by decide +kernel
theorem v128758 : checked 16 128758 = true := by decide +kernel
theorem v257518 : checked 17 257518 = true := by decide +kernel
theorem v515038 : checked 18 515038 = true := by decide +kernel
theorem v1030078 : checked 19 1030078 = true := by decide +kernel
theorem v2060158 : checked 20 2060158 = true := by decide +kernel
theorem v4120318 : checked 21 4120318 = true := by decide +kernel
theorem v8240638 : checked 22 8240638 = true := by decide +kernel
theorem v16481278 : checked 23 16481278 = true := by decide +kernel
theorem v16481279 : checked 23 16481279 = true := by decide +kernel
theorem v8240639 : checked 22 8240639 = true := join 22 8240639 (by decide +kernel) v16481278 v16481279
theorem v4120319 : checked 21 4120319 = true := join 21 4120319 (by decide +kernel) v8240638 v8240639
theorem v2060159 : checked 20 2060159 = true := join 20 2060159 (by decide +kernel) v4120318 v4120319
theorem v1030079 : checked 19 1030079 = true := join 19 1030079 (by decide +kernel) v2060158 v2060159
theorem v515039 : checked 18 515039 = true := join 18 515039 (by decide +kernel) v1030078 v1030079
theorem v257519 : checked 17 257519 = true := join 17 257519 (by decide +kernel) v515038 v515039
theorem v128759 : checked 16 128759 = true := join 16 128759 (by decide +kernel) v257518 v257519
theorem v64379 : checked 15 64379 = true := join 15 64379 (by decide +kernel) v128758 v128759
theorem v32189 : checked 14 32189 = true := join 14 32189 (by decide +kernel) v64378 v64379
theorem v16094 : checked 13 16094 = true := join 13 16094 (by decide +kernel) v32188 v32189
theorem v64380 : checked 15 64380 = true := by decide +kernel
theorem v128762 : checked 16 128762 = true := by decide +kernel
theorem v128763 : checked 16 128763 = true := by decide +kernel
theorem v64381 : checked 15 64381 = true := join 15 64381 (by decide +kernel) v128762 v128763
theorem v32190 : checked 14 32190 = true := join 14 32190 (by decide +kernel) v64380 v64381
theorem v128764 : checked 16 128764 = true := by decide +kernel
theorem v128765 : checked 16 128765 = true := by decide +kernel
theorem v64382 : checked 15 64382 = true := join 15 64382 (by decide +kernel) v128764 v128765
theorem v257532 : checked 17 257532 = true := by decide +kernel
theorem v515066 : checked 18 515066 = true := by decide +kernel
theorem v1030134 : checked 19 1030134 = true := by decide +kernel
theorem v2060270 : checked 20 2060270 = true := by decide +kernel
theorem v4120542 : checked 21 4120542 = true := by decide +kernel
theorem v8241086 : checked 22 8241086 = true := by decide +kernel
theorem v8241087 : checked 22 8241087 = true := by decide +kernel
theorem v4120543 : checked 21 4120543 = true := join 21 4120543 (by decide +kernel) v8241086 v8241087
theorem v2060271 : checked 20 2060271 = true := join 20 2060271 (by decide +kernel) v4120542 v4120543
theorem v1030135 : checked 19 1030135 = true := join 19 1030135 (by decide +kernel) v2060270 v2060271
theorem v515067 : checked 18 515067 = true := join 18 515067 (by decide +kernel) v1030134 v1030135
theorem v257533 : checked 17 257533 = true := join 17 257533 (by decide +kernel) v515066 v515067
theorem v128766 : checked 16 128766 = true := join 16 128766 (by decide +kernel) v257532 v257533
theorem v515068 : checked 18 515068 = true := by decide +kernel
theorem v1030138 : checked 19 1030138 = true := by decide +kernel
theorem v2060278 : checked 20 2060278 = true := by decide +kernel
theorem v4120558 : checked 21 4120558 = true := by decide +kernel
theorem v8241118 : checked 22 8241118 = true := by decide +kernel
theorem v8241119 : checked 22 8241119 = true := by decide +kernel
theorem v4120559 : checked 21 4120559 = true := join 21 4120559 (by decide +kernel) v8241118 v8241119
theorem v2060279 : checked 20 2060279 = true := join 20 2060279 (by decide +kernel) v4120558 v4120559
theorem v1030139 : checked 19 1030139 = true := join 19 1030139 (by decide +kernel) v2060278 v2060279
theorem v515069 : checked 18 515069 = true := join 18 515069 (by decide +kernel) v1030138 v1030139
theorem v257534 : checked 17 257534 = true := join 17 257534 (by decide +kernel) v515068 v515069
theorem v1030140 : checked 19 1030140 = true := by decide +kernel
theorem v2060282 : checked 20 2060282 = true := by decide +kernel
theorem v4120566 : checked 21 4120566 = true := by decide +kernel
theorem v8241134 : checked 22 8241134 = true := by decide +kernel
theorem v8241135 : checked 22 8241135 = true := by decide +kernel
theorem v4120567 : checked 21 4120567 = true := join 21 4120567 (by decide +kernel) v8241134 v8241135
theorem v2060283 : checked 20 2060283 = true := join 20 2060283 (by decide +kernel) v4120566 v4120567
theorem v1030141 : checked 19 1030141 = true := join 19 1030141 (by decide +kernel) v2060282 v2060283
theorem v515070 : checked 18 515070 = true := join 18 515070 (by decide +kernel) v1030140 v1030141
theorem v2060284 : checked 20 2060284 = true := by decide +kernel
theorem v4120570 : checked 21 4120570 = true := by decide +kernel
theorem v8241142 : checked 22 8241142 = true := by decide +kernel
theorem v16482286 : checked 23 16482286 = true := by decide +kernel
theorem v16482287 : checked 23 16482287 = true := by decide +kernel
theorem v8241143 : checked 22 8241143 = true := join 22 8241143 (by decide +kernel) v16482286 v16482287
theorem v4120571 : checked 21 4120571 = true := join 21 4120571 (by decide +kernel) v8241142 v8241143
theorem v2060285 : checked 20 2060285 = true := join 20 2060285 (by decide +kernel) v4120570 v4120571
theorem v1030142 : checked 19 1030142 = true := join 19 1030142 (by decide +kernel) v2060284 v2060285
theorem v2060286 : checked 20 2060286 = true := by decide +kernel
theorem v4120574 : checked 21 4120574 = true := by decide +kernel
theorem v8241150 : checked 22 8241150 = true := by decide +kernel
theorem v16482302 : checked 23 16482302 = true := by decide +kernel
theorem v32964606 : checked 24 32964606 = true := by decide +kernel
theorem v65929214 : checked 25 65929214 = true := by decide +kernel
theorem v131858430 : checked 26 131858430 = true := by decide +kernel
theorem v263716862 : checked 27 263716862 = true := by decide +kernel
theorem v527433726 : checked 28 527433726 = true := by decide +kernel
theorem v1054867454 : checked 29 1054867454 = true := by decide +kernel
theorem v2109734910 : checked 30 2109734910 = true := by decide +kernel
theorem v4219469822 : checked 31 4219469822 = true := by decide +kernel
theorem v8438939646 : checked 32 8438939646 = true := by decide +kernel
theorem v16877879294 : checked 33 16877879294 = true := by decide +kernel
theorem v33755758590 : checked 34 33755758590 = true := by decide +kernel
theorem v67511517182 : checked 35 67511517182 = true := by decide +kernel
theorem v135023034366 : checked 36 135023034366 = true := by decide +kernel
theorem v270046068734 : checked 37 270046068734 = true := by decide +kernel
theorem v540092137470 : checked 38 540092137470 = true := by decide +kernel
theorem v1080184274942 : checked 39 1080184274942 = true := by decide +kernel
theorem v2160368549886 : checked 40 2160368549886 = true := by decide +kernel
theorem v4320737099774 : checked 41 4320737099774 = true := by decide +kernel
theorem v8641474199550 : checked 42 8641474199550 = true := by decide +kernel
theorem v17282948399102 : checked 43 17282948399102 = true := by decide +kernel
theorem v34565896798206 : checked 44 34565896798206 = true := by decide +kernel
theorem v69131793596414 : checked 45 69131793596414 = true := by decide +kernel
theorem v69131793596415 : checked 45 69131793596415 = true := by decide +kernel
theorem v34565896798207 : checked 44 34565896798207 = true := join 44 34565896798207 (by decide +kernel) v69131793596414 v69131793596415
theorem v17282948399103 : checked 43 17282948399103 = true := join 43 17282948399103 (by decide +kernel) v34565896798206 v34565896798207
theorem v8641474199551 : checked 42 8641474199551 = true := join 42 8641474199551 (by decide +kernel) v17282948399102 v17282948399103
theorem v4320737099775 : checked 41 4320737099775 = true := join 41 4320737099775 (by decide +kernel) v8641474199550 v8641474199551
theorem v2160368549887 : checked 40 2160368549887 = true := join 40 2160368549887 (by decide +kernel) v4320737099774 v4320737099775
theorem v1080184274943 : checked 39 1080184274943 = true := join 39 1080184274943 (by decide +kernel) v2160368549886 v2160368549887
theorem v540092137471 : checked 38 540092137471 = true := join 38 540092137471 (by decide +kernel) v1080184274942 v1080184274943
theorem v270046068735 : checked 37 270046068735 = true := join 37 270046068735 (by decide +kernel) v540092137470 v540092137471
theorem v135023034367 : checked 36 135023034367 = true := join 36 135023034367 (by decide +kernel) v270046068734 v270046068735
theorem v67511517183 : checked 35 67511517183 = true := join 35 67511517183 (by decide +kernel) v135023034366 v135023034367
theorem v33755758591 : checked 34 33755758591 = true := join 34 33755758591 (by decide +kernel) v67511517182 v67511517183
theorem v16877879295 : checked 33 16877879295 = true := join 33 16877879295 (by decide +kernel) v33755758590 v33755758591
theorem v8438939647 : checked 32 8438939647 = true := join 32 8438939647 (by decide +kernel) v16877879294 v16877879295
theorem v4219469823 : checked 31 4219469823 = true := join 31 4219469823 (by decide +kernel) v8438939646 v8438939647
theorem v2109734911 : checked 30 2109734911 = true := join 30 2109734911 (by decide +kernel) v4219469822 v4219469823
theorem v1054867455 : checked 29 1054867455 = true := join 29 1054867455 (by decide +kernel) v2109734910 v2109734911
theorem v527433727 : checked 28 527433727 = true := join 28 527433727 (by decide +kernel) v1054867454 v1054867455
theorem v263716863 : checked 27 263716863 = true := join 27 263716863 (by decide +kernel) v527433726 v527433727
theorem v131858431 : checked 26 131858431 = true := join 26 131858431 (by decide +kernel) v263716862 v263716863
theorem v65929215 : checked 25 65929215 = true := join 25 65929215 (by decide +kernel) v131858430 v131858431
theorem v32964607 : checked 24 32964607 = true := join 24 32964607 (by decide +kernel) v65929214 v65929215
theorem v16482303 : checked 23 16482303 = true := join 23 16482303 (by decide +kernel) v32964606 v32964607
theorem v8241151 : checked 22 8241151 = true := join 22 8241151 (by decide +kernel) v16482302 v16482303
theorem v4120575 : checked 21 4120575 = true := join 21 4120575 (by decide +kernel) v8241150 v8241151
theorem v2060287 : checked 20 2060287 = true := join 20 2060287 (by decide +kernel) v4120574 v4120575
theorem v1030143 : checked 19 1030143 = true := join 19 1030143 (by decide +kernel) v2060286 v2060287
theorem v515071 : checked 18 515071 = true := join 18 515071 (by decide +kernel) v1030142 v1030143
theorem v257535 : checked 17 257535 = true := join 17 257535 (by decide +kernel) v515070 v515071
theorem v128767 : checked 16 128767 = true := join 16 128767 (by decide +kernel) v257534 v257535
theorem v64383 : checked 15 64383 = true := join 15 64383 (by decide +kernel) v128766 v128767
theorem v32191 : checked 14 32191 = true := join 14 32191 (by decide +kernel) v64382 v64383
theorem v16095 : checked 13 16095 = true := join 13 16095 (by decide +kernel) v32190 v32191
theorem v8047 : checked 12 8047 = true := join 12 8047 (by decide +kernel) v16094 v16095
theorem v4023 : checked 11 4023 = true := join 11 4023 (by decide +kernel) v8046 v8047
theorem v2011 : checked 10 2011 = true := join 10 2011 (by decide +kernel) v4022 v4023
theorem v1005 : checked 9 1005 = true := join 9 1005 (by decide +kernel) v2010 v2011
theorem v502 : checked 8 502 = true := join 8 502 (by decide +kernel) v1004 v1005

end Erdos789
