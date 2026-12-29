import ErdosNotes.P789.Input

set_option maxRecDepth 8192
set_option maxHeartbeats 0
namespace Erdos789

theorem v16776188 : checked 23 16776188 = true := by decide +kernel
theorem v33552378 : checked 24 33552378 = true := by decide +kernel
theorem v67104758 : checked 25 67104758 = true := by decide +kernel
theorem v134209518 : checked 26 134209518 = true := by decide +kernel
theorem v268419038 : checked 27 268419038 = true := by decide +kernel
theorem v536838078 : checked 28 536838078 = true := by decide +kernel
theorem v1073676158 : checked 29 1073676158 = true := by decide +kernel
theorem v2147352318 : checked 30 2147352318 = true := by decide +kernel
theorem v4294704638 : checked 31 4294704638 = true := by decide +kernel
theorem v8589409278 : checked 32 8589409278 = true := by decide +kernel
theorem v17178818558 : checked 33 17178818558 = true := by decide +kernel
theorem v34357637118 : checked 34 34357637118 = true := by decide +kernel
theorem v68715274238 : checked 35 68715274238 = true := by decide +kernel
theorem v137430548478 : checked 36 137430548478 = true := by decide +kernel
theorem v274861096958 : checked 37 274861096958 = true := by decide +kernel
theorem v549722193918 : checked 38 549722193918 = true := by decide +kernel
theorem v1099444387838 : checked 39 1099444387838 = true := by decide +kernel
theorem v2198888775678 : checked 40 2198888775678 = true := by decide +kernel
theorem v4397777551358 : checked 41 4397777551358 = true := by decide +kernel
theorem v4397777551359 : checked 41 4397777551359 = true := by decide +kernel
theorem v2198888775679 : checked 40 2198888775679 = true := join 40 2198888775679 (by decide +kernel) v4397777551358 v4397777551359
theorem v1099444387839 : checked 39 1099444387839 = true := join 39 1099444387839 (by decide +kernel) v2198888775678 v2198888775679
theorem v549722193919 : checked 38 549722193919 = true := join 38 549722193919 (by decide +kernel) v1099444387838 v1099444387839
theorem v274861096959 : checked 37 274861096959 = true := join 37 274861096959 (by decide +kernel) v549722193918 v549722193919
theorem v137430548479 : checked 36 137430548479 = true := join 36 137430548479 (by decide +kernel) v274861096958 v274861096959
theorem v68715274239 : checked 35 68715274239 = true := join 35 68715274239 (by decide +kernel) v137430548478 v137430548479
theorem v34357637119 : checked 34 34357637119 = true := join 34 34357637119 (by decide +kernel) v68715274238 v68715274239
theorem v17178818559 : checked 33 17178818559 = true := join 33 17178818559 (by decide +kernel) v34357637118 v34357637119
theorem v8589409279 : checked 32 8589409279 = true := join 32 8589409279 (by decide +kernel) v17178818558 v17178818559
theorem v4294704639 : checked 31 4294704639 = true := join 31 4294704639 (by decide +kernel) v8589409278 v8589409279
theorem v2147352319 : checked 30 2147352319 = true := join 30 2147352319 (by decide +kernel) v4294704638 v4294704639
theorem v1073676159 : checked 29 1073676159 = true := join 29 1073676159 (by decide +kernel) v2147352318 v2147352319
theorem v536838079 : checked 28 536838079 = true := join 28 536838079 (by decide +kernel) v1073676158 v1073676159
theorem v268419039 : checked 27 268419039 = true := join 27 268419039 (by decide +kernel) v536838078 v536838079
theorem v134209519 : checked 26 134209519 = true := join 26 134209519 (by decide +kernel) v268419038 v268419039
theorem v67104759 : checked 25 67104759 = true := join 25 67104759 (by decide +kernel) v134209518 v134209519
theorem v33552379 : checked 24 33552379 = true := join 24 33552379 (by decide +kernel) v67104758 v67104759
theorem v16776189 : checked 23 16776189 = true := join 23 16776189 (by decide +kernel) v33552378 v33552379
theorem v8388094 : checked 22 8388094 = true := join 22 8388094 (by decide +kernel) v16776188 v16776189
theorem v33552380 : checked 24 33552380 = true := by decide +kernel
theorem v67104762 : checked 25 67104762 = true := by decide +kernel
theorem v134209526 : checked 26 134209526 = true := by decide +kernel
theorem v268419054 : checked 27 268419054 = true := by decide +kernel
theorem v536838110 : checked 28 536838110 = true := by decide +kernel
theorem v1073676222 : checked 29 1073676222 = true := by decide +kernel
theorem v2147352446 : checked 30 2147352446 = true := by decide +kernel
theorem v4294704894 : checked 31 4294704894 = true := by decide +kernel
theorem v8589409790 : checked 32 8589409790 = true := by decide +kernel
theorem v17178819582 : checked 33 17178819582 = true := by decide +kernel
theorem v34357639166 : checked 34 34357639166 = true := by decide +kernel
theorem v68715278334 : checked 35 68715278334 = true := by decide +kernel
theorem v137430556670 : checked 36 137430556670 = true := by decide +kernel
theorem v274861113342 : checked 37 274861113342 = true := by decide +kernel
theorem v549722226686 : checked 38 549722226686 = true := by decide +kernel
theorem v1099444453374 : checked 39 1099444453374 = true := by decide +kernel
theorem v2198888906750 : checked 40 2198888906750 = true := by decide +kernel
theorem v4397777813502 : checked 41 4397777813502 = true := by decide +kernel
theorem v8795555627006 : checked 42 8795555627006 = true := by decide +kernel
theorem v17591111254014 : checked 43 17591111254014 = true := by decide +kernel
theorem v17591111254015 : checked 43 17591111254015 = true := by decide +kernel
theorem v8795555627007 : checked 42 8795555627007 = true := join 42 8795555627007 (by decide +kernel) v17591111254014 v17591111254015
theorem v4397777813503 : checked 41 4397777813503 = true := join 41 4397777813503 (by decide +kernel) v8795555627006 v8795555627007
theorem v2198888906751 : checked 40 2198888906751 = true := join 40 2198888906751 (by decide +kernel) v4397777813502 v4397777813503
theorem v1099444453375 : checked 39 1099444453375 = true := join 39 1099444453375 (by decide +kernel) v2198888906750 v2198888906751
theorem v549722226687 : checked 38 549722226687 = true := join 38 549722226687 (by decide +kernel) v1099444453374 v1099444453375
theorem v274861113343 : checked 37 274861113343 = true := join 37 274861113343 (by decide +kernel) v549722226686 v549722226687
theorem v137430556671 : checked 36 137430556671 = true := join 36 137430556671 (by decide +kernel) v274861113342 v274861113343
theorem v68715278335 : checked 35 68715278335 = true := join 35 68715278335 (by decide +kernel) v137430556670 v137430556671
theorem v34357639167 : checked 34 34357639167 = true := join 34 34357639167 (by decide +kernel) v68715278334 v68715278335
theorem v17178819583 : checked 33 17178819583 = true := join 33 17178819583 (by decide +kernel) v34357639166 v34357639167
theorem v8589409791 : checked 32 8589409791 = true := join 32 8589409791 (by decide +kernel) v17178819582 v17178819583
theorem v4294704895 : checked 31 4294704895 = true := join 31 4294704895 (by decide +kernel) v8589409790 v8589409791
theorem v2147352447 : checked 30 2147352447 = true := join 30 2147352447 (by decide +kernel) v4294704894 v4294704895
theorem v1073676223 : checked 29 1073676223 = true := join 29 1073676223 (by decide +kernel) v2147352446 v2147352447
theorem v536838111 : checked 28 536838111 = true := join 28 536838111 (by decide +kernel) v1073676222 v1073676223
theorem v268419055 : checked 27 268419055 = true := join 27 268419055 (by decide +kernel) v536838110 v536838111
theorem v134209527 : checked 26 134209527 = true := join 26 134209527 (by decide +kernel) v268419054 v268419055
theorem v67104763 : checked 25 67104763 = true := join 25 67104763 (by decide +kernel) v134209526 v134209527
theorem v33552381 : checked 24 33552381 = true := join 24 33552381 (by decide +kernel) v67104762 v67104763
theorem v16776190 : checked 23 16776190 = true := join 23 16776190 (by decide +kernel) v33552380 v33552381
theorem v67104764 : checked 25 67104764 = true := by decide +kernel
theorem v134209530 : checked 26 134209530 = true := by decide +kernel
theorem v268419062 : checked 27 268419062 = true := by decide +kernel
theorem v536838126 : checked 28 536838126 = true := by decide +kernel
theorem v1073676254 : checked 29 1073676254 = true := by decide +kernel
theorem v2147352510 : checked 30 2147352510 = true := by decide +kernel
theorem v4294705022 : checked 31 4294705022 = true := by decide +kernel
theorem v8589410046 : checked 32 8589410046 = true := by decide +kernel
theorem v17178820094 : checked 33 17178820094 = true := by decide +kernel
theorem v34357640190 : checked 34 34357640190 = true := by decide +kernel
theorem v68715280382 : checked 35 68715280382 = true := by decide +kernel
theorem v137430560766 : checked 36 137430560766 = true := by decide +kernel
theorem v274861121534 : checked 37 274861121534 = true := by decide +kernel
theorem v549722243070 : checked 38 549722243070 = true := by decide +kernel
theorem v1099444486142 : checked 39 1099444486142 = true := by decide +kernel
theorem v2198888972286 : checked 40 2198888972286 = true := by decide +kernel
theorem v4397777944574 : checked 41 4397777944574 = true := by decide +kernel
theorem v4397777944575 : checked 41 4397777944575 = true := by decide +kernel
theorem v2198888972287 : checked 40 2198888972287 = true := join 40 2198888972287 (by decide +kernel) v4397777944574 v4397777944575
theorem v1099444486143 : checked 39 1099444486143 = true := join 39 1099444486143 (by decide +kernel) v2198888972286 v2198888972287
theorem v549722243071 : checked 38 549722243071 = true := join 38 549722243071 (by decide +kernel) v1099444486142 v1099444486143
theorem v274861121535 : checked 37 274861121535 = true := join 37 274861121535 (by decide +kernel) v549722243070 v549722243071
theorem v137430560767 : checked 36 137430560767 = true := join 36 137430560767 (by decide +kernel) v274861121534 v274861121535
theorem v68715280383 : checked 35 68715280383 = true := join 35 68715280383 (by decide +kernel) v137430560766 v137430560767
theorem v34357640191 : checked 34 34357640191 = true := join 34 34357640191 (by decide +kernel) v68715280382 v68715280383
theorem v17178820095 : checked 33 17178820095 = true := join 33 17178820095 (by decide +kernel) v34357640190 v34357640191
theorem v8589410047 : checked 32 8589410047 = true := join 32 8589410047 (by decide +kernel) v17178820094 v17178820095
theorem v4294705023 : checked 31 4294705023 = true := join 31 4294705023 (by decide +kernel) v8589410046 v8589410047
theorem v2147352511 : checked 30 2147352511 = true := join 30 2147352511 (by decide +kernel) v4294705022 v4294705023
theorem v1073676255 : checked 29 1073676255 = true := join 29 1073676255 (by decide +kernel) v2147352510 v2147352511
theorem v536838127 : checked 28 536838127 = true := join 28 536838127 (by decide +kernel) v1073676254 v1073676255
theorem v268419063 : checked 27 268419063 = true := join 27 268419063 (by decide +kernel) v536838126 v536838127
theorem v134209531 : checked 26 134209531 = true := join 26 134209531 (by decide +kernel) v268419062 v268419063
theorem v67104765 : checked 25 67104765 = true := join 25 67104765 (by decide +kernel) v134209530 v134209531
theorem v33552382 : checked 24 33552382 = true := join 24 33552382 (by decide +kernel) v67104764 v67104765
theorem v134209532 : checked 26 134209532 = true := by decide +kernel
theorem v268419066 : checked 27 268419066 = true := by decide +kernel
theorem v536838134 : checked 28 536838134 = true := by decide +kernel
theorem v1073676270 : checked 29 1073676270 = true := by decide +kernel
theorem v2147352542 : checked 30 2147352542 = true := by decide +kernel
theorem v4294705086 : checked 31 4294705086 = true := by decide +kernel
theorem v8589410174 : checked 32 8589410174 = true := by decide +kernel
theorem v17178820350 : checked 33 17178820350 = true := by decide +kernel
theorem v34357640702 : checked 34 34357640702 = true := by decide +kernel
theorem v68715281406 : checked 35 68715281406 = true := by decide +kernel
theorem v137430562814 : checked 36 137430562814 = true := by decide +kernel
theorem v274861125630 : checked 37 274861125630 = true := by decide +kernel
theorem v549722251262 : checked 38 549722251262 = true := by decide +kernel
theorem v1099444502526 : checked 39 1099444502526 = true := by decide +kernel
theorem v2198889005054 : checked 40 2198889005054 = true := by decide +kernel
theorem v4397778010110 : checked 41 4397778010110 = true := by decide +kernel
theorem v8795556020222 : checked 42 8795556020222 = true := by decide +kernel
theorem v8795556020223 : checked 42 8795556020223 = true := by decide +kernel
theorem v4397778010111 : checked 41 4397778010111 = true := join 41 4397778010111 (by decide +kernel) v8795556020222 v8795556020223
theorem v2198889005055 : checked 40 2198889005055 = true := join 40 2198889005055 (by decide +kernel) v4397778010110 v4397778010111
theorem v1099444502527 : checked 39 1099444502527 = true := join 39 1099444502527 (by decide +kernel) v2198889005054 v2198889005055
theorem v549722251263 : checked 38 549722251263 = true := join 38 549722251263 (by decide +kernel) v1099444502526 v1099444502527
theorem v274861125631 : checked 37 274861125631 = true := join 37 274861125631 (by decide +kernel) v549722251262 v549722251263
theorem v137430562815 : checked 36 137430562815 = true := join 36 137430562815 (by decide +kernel) v274861125630 v274861125631
theorem v68715281407 : checked 35 68715281407 = true := join 35 68715281407 (by decide +kernel) v137430562814 v137430562815
theorem v34357640703 : checked 34 34357640703 = true := join 34 34357640703 (by decide +kernel) v68715281406 v68715281407
theorem v17178820351 : checked 33 17178820351 = true := join 33 17178820351 (by decide +kernel) v34357640702 v34357640703
theorem v8589410175 : checked 32 8589410175 = true := join 32 8589410175 (by decide +kernel) v17178820350 v17178820351
theorem v4294705087 : checked 31 4294705087 = true := join 31 4294705087 (by decide +kernel) v8589410174 v8589410175
theorem v2147352543 : checked 30 2147352543 = true := join 30 2147352543 (by decide +kernel) v4294705086 v4294705087
theorem v1073676271 : checked 29 1073676271 = true := join 29 1073676271 (by decide +kernel) v2147352542 v2147352543
theorem v536838135 : checked 28 536838135 = true := join 28 536838135 (by decide +kernel) v1073676270 v1073676271
theorem v268419067 : checked 27 268419067 = true := join 27 268419067 (by decide +kernel) v536838134 v536838135
theorem v134209533 : checked 26 134209533 = true := join 26 134209533 (by decide +kernel) v268419066 v268419067
theorem v67104766 : checked 25 67104766 = true := join 25 67104766 (by decide +kernel) v134209532 v134209533
theorem v268419068 : checked 27 268419068 = true := by decide +kernel
theorem v536838138 : checked 28 536838138 = true := by decide +kernel
theorem v1073676278 : checked 29 1073676278 = true := by decide +kernel
theorem v2147352558 : checked 30 2147352558 = true := by decide +kernel
theorem v4294705118 : checked 31 4294705118 = true := by decide +kernel
theorem v8589410238 : checked 32 8589410238 = true := by decide +kernel
theorem v17178820478 : checked 33 17178820478 = true := by decide +kernel
theorem v34357640958 : checked 34 34357640958 = true := by decide +kernel
theorem v68715281918 : checked 35 68715281918 = true := by decide +kernel
theorem v137430563838 : checked 36 137430563838 = true := by decide +kernel
theorem v274861127678 : checked 37 274861127678 = true := by decide +kernel
theorem v549722255358 : checked 38 549722255358 = true := by decide +kernel
theorem v1099444510718 : checked 39 1099444510718 = true := by decide +kernel
theorem v2198889021438 : checked 40 2198889021438 = true := by decide +kernel
theorem v4397778042878 : checked 41 4397778042878 = true := by decide +kernel
theorem v8795556085758 : checked 42 8795556085758 = true := by decide +kernel
theorem v17591112171518 : checked 43 17591112171518 = true := by decide +kernel
theorem v17591112171519 : checked 43 17591112171519 = true := by decide +kernel
theorem v8795556085759 : checked 42 8795556085759 = true := join 42 8795556085759 (by decide +kernel) v17591112171518 v17591112171519
theorem v4397778042879 : checked 41 4397778042879 = true := join 41 4397778042879 (by decide +kernel) v8795556085758 v8795556085759
theorem v2198889021439 : checked 40 2198889021439 = true := join 40 2198889021439 (by decide +kernel) v4397778042878 v4397778042879
theorem v1099444510719 : checked 39 1099444510719 = true := join 39 1099444510719 (by decide +kernel) v2198889021438 v2198889021439
theorem v549722255359 : checked 38 549722255359 = true := join 38 549722255359 (by decide +kernel) v1099444510718 v1099444510719
theorem v274861127679 : checked 37 274861127679 = true := join 37 274861127679 (by decide +kernel) v549722255358 v549722255359
theorem v137430563839 : checked 36 137430563839 = true := join 36 137430563839 (by decide +kernel) v274861127678 v274861127679
theorem v68715281919 : checked 35 68715281919 = true := join 35 68715281919 (by decide +kernel) v137430563838 v137430563839
theorem v34357640959 : checked 34 34357640959 = true := join 34 34357640959 (by decide +kernel) v68715281918 v68715281919
theorem v17178820479 : checked 33 17178820479 = true := join 33 17178820479 (by decide +kernel) v34357640958 v34357640959
theorem v8589410239 : checked 32 8589410239 = true := join 32 8589410239 (by decide +kernel) v17178820478 v17178820479
theorem v4294705119 : checked 31 4294705119 = true := join 31 4294705119 (by decide +kernel) v8589410238 v8589410239
theorem v2147352559 : checked 30 2147352559 = true := join 30 2147352559 (by decide +kernel) v4294705118 v4294705119
theorem v1073676279 : checked 29 1073676279 = true := join 29 1073676279 (by decide +kernel) v2147352558 v2147352559
theorem v536838139 : checked 28 536838139 = true := join 28 536838139 (by decide +kernel) v1073676278 v1073676279
theorem v268419069 : checked 27 268419069 = true := join 27 268419069 (by decide +kernel) v536838138 v536838139
theorem v134209534 : checked 26 134209534 = true := join 26 134209534 (by decide +kernel) v268419068 v268419069
theorem v536838140 : checked 28 536838140 = true := by decide +kernel
theorem v1073676282 : checked 29 1073676282 = true := by decide +kernel
theorem v2147352566 : checked 30 2147352566 = true := by decide +kernel
theorem v4294705134 : checked 31 4294705134 = true := by decide +kernel
theorem v8589410270 : checked 32 8589410270 = true := by decide +kernel
theorem v17178820542 : checked 33 17178820542 = true := by decide +kernel
theorem v34357641086 : checked 34 34357641086 = true := by decide +kernel
theorem v68715282174 : checked 35 68715282174 = true := by decide +kernel
theorem v137430564350 : checked 36 137430564350 = true := by decide +kernel
theorem v274861128702 : checked 37 274861128702 = true := by decide +kernel
theorem v549722257406 : checked 38 549722257406 = true := by decide +kernel
theorem v1099444514814 : checked 39 1099444514814 = true := by decide +kernel
theorem v2198889029630 : checked 40 2198889029630 = true := by decide +kernel
theorem v4397778059262 : checked 41 4397778059262 = true := by decide +kernel
theorem v4397778059263 : checked 41 4397778059263 = true := by decide +kernel
theorem v2198889029631 : checked 40 2198889029631 = true := join 40 2198889029631 (by decide +kernel) v4397778059262 v4397778059263
theorem v1099444514815 : checked 39 1099444514815 = true := join 39 1099444514815 (by decide +kernel) v2198889029630 v2198889029631
theorem v549722257407 : checked 38 549722257407 = true := join 38 549722257407 (by decide +kernel) v1099444514814 v1099444514815
theorem v274861128703 : checked 37 274861128703 = true := join 37 274861128703 (by decide +kernel) v549722257406 v549722257407
theorem v137430564351 : checked 36 137430564351 = true := join 36 137430564351 (by decide +kernel) v274861128702 v274861128703
theorem v68715282175 : checked 35 68715282175 = true := join 35 68715282175 (by decide +kernel) v137430564350 v137430564351
theorem v34357641087 : checked 34 34357641087 = true := join 34 34357641087 (by decide +kernel) v68715282174 v68715282175
theorem v17178820543 : checked 33 17178820543 = true := join 33 17178820543 (by decide +kernel) v34357641086 v34357641087
theorem v8589410271 : checked 32 8589410271 = true := join 32 8589410271 (by decide +kernel) v17178820542 v17178820543
theorem v4294705135 : checked 31 4294705135 = true := join 31 4294705135 (by decide +kernel) v8589410270 v8589410271
theorem v2147352567 : checked 30 2147352567 = true := join 30 2147352567 (by decide +kernel) v4294705134 v4294705135
theorem v1073676283 : checked 29 1073676283 = true := join 29 1073676283 (by decide +kernel) v2147352566 v2147352567
theorem v536838141 : checked 28 536838141 = true := join 28 536838141 (by decide +kernel) v1073676282 v1073676283
theorem v268419070 : checked 27 268419070 = true := join 27 268419070 (by decide +kernel) v536838140 v536838141
theorem v1073676284 : checked 29 1073676284 = true := by decide +kernel
theorem v2147352570 : checked 30 2147352570 = true := by decide +kernel
theorem v4294705142 : checked 31 4294705142 = true := by decide +kernel
theorem v8589410286 : checked 32 8589410286 = true := by decide +kernel
theorem v17178820574 : checked 33 17178820574 = true := by decide +kernel
theorem v34357641150 : checked 34 34357641150 = true := by decide +kernel
theorem v68715282302 : checked 35 68715282302 = true := by decide +kernel
theorem v137430564606 : checked 36 137430564606 = true := by decide +kernel
theorem v274861129214 : checked 37 274861129214 = true := by decide +kernel
theorem v549722258430 : checked 38 549722258430 = true := by decide +kernel
theorem v1099444516862 : checked 39 1099444516862 = true := by decide +kernel
theorem v2198889033726 : checked 40 2198889033726 = true := by decide +kernel
theorem v4397778067454 : checked 41 4397778067454 = true := by decide +kernel
theorem v8795556134910 : checked 42 8795556134910 = true := by decide +kernel
theorem v8795556134911 : checked 42 8795556134911 = true := by decide +kernel
theorem v4397778067455 : checked 41 4397778067455 = true := join 41 4397778067455 (by decide +kernel) v8795556134910 v8795556134911
theorem v2198889033727 : checked 40 2198889033727 = true := join 40 2198889033727 (by decide +kernel) v4397778067454 v4397778067455
theorem v1099444516863 : checked 39 1099444516863 = true := join 39 1099444516863 (by decide +kernel) v2198889033726 v2198889033727
theorem v549722258431 : checked 38 549722258431 = true := join 38 549722258431 (by decide +kernel) v1099444516862 v1099444516863
theorem v274861129215 : checked 37 274861129215 = true := join 37 274861129215 (by decide +kernel) v549722258430 v549722258431
theorem v137430564607 : checked 36 137430564607 = true := join 36 137430564607 (by decide +kernel) v274861129214 v274861129215
theorem v68715282303 : checked 35 68715282303 = true := join 35 68715282303 (by decide +kernel) v137430564606 v137430564607
theorem v34357641151 : checked 34 34357641151 = true := join 34 34357641151 (by decide +kernel) v68715282302 v68715282303
theorem v17178820575 : checked 33 17178820575 = true := join 33 17178820575 (by decide +kernel) v34357641150 v34357641151
theorem v8589410287 : checked 32 8589410287 = true := join 32 8589410287 (by decide +kernel) v17178820574 v17178820575
theorem v4294705143 : checked 31 4294705143 = true := join 31 4294705143 (by decide +kernel) v8589410286 v8589410287
theorem v2147352571 : checked 30 2147352571 = true := join 30 2147352571 (by decide +kernel) v4294705142 v4294705143
theorem v1073676285 : checked 29 1073676285 = true := join 29 1073676285 (by decide +kernel) v2147352570 v2147352571
theorem v536838142 : checked 28 536838142 = true := join 28 536838142 (by decide +kernel) v1073676284 v1073676285

end Erdos789
