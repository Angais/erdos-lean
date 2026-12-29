import ErdosNotes.P789.Input

set_option maxRecDepth 8192
set_option maxHeartbeats 0
namespace Erdos789

theorem v16312 : checked 13 16312 = true := by decide +kernel
theorem v32626 : checked 14 32626 = true := by decide +kernel
theorem v65254 : checked 15 65254 = true := by decide +kernel
theorem v130510 : checked 16 130510 = true := by decide +kernel
theorem v130511 : checked 16 130511 = true := by decide +kernel
theorem v65255 : checked 15 65255 = true := join 15 65255 (by decide +kernel) v130510 v130511
theorem v32627 : checked 14 32627 = true := join 14 32627 (by decide +kernel) v65254 v65255
theorem v16313 : checked 13 16313 = true := join 13 16313 (by decide +kernel) v32626 v32627
theorem v8156 : checked 12 8156 = true := join 12 8156 (by decide +kernel) v16312 v16313
theorem v32628 : checked 14 32628 = true := by decide +kernel
theorem v65258 : checked 15 65258 = true := by decide +kernel
theorem v130518 : checked 16 130518 = true := by decide +kernel
theorem v261038 : checked 17 261038 = true := by decide +kernel
theorem v522078 : checked 18 522078 = true := by decide +kernel
theorem v1044158 : checked 19 1044158 = true := by decide +kernel
theorem v1044159 : checked 19 1044159 = true := by decide +kernel
theorem v522079 : checked 18 522079 = true := join 18 522079 (by decide +kernel) v1044158 v1044159
theorem v261039 : checked 17 261039 = true := join 17 261039 (by decide +kernel) v522078 v522079
theorem v130519 : checked 16 130519 = true := join 16 130519 (by decide +kernel) v261038 v261039
theorem v65259 : checked 15 65259 = true := join 15 65259 (by decide +kernel) v130518 v130519
theorem v32629 : checked 14 32629 = true := join 14 32629 (by decide +kernel) v65258 v65259
theorem v16314 : checked 13 16314 = true := join 13 16314 (by decide +kernel) v32628 v32629
theorem v65260 : checked 15 65260 = true := by decide +kernel
theorem v130522 : checked 16 130522 = true := by decide +kernel
theorem v261046 : checked 17 261046 = true := by decide +kernel
theorem v522094 : checked 18 522094 = true := by decide +kernel
theorem v1044190 : checked 19 1044190 = true := by decide +kernel
theorem v1044191 : checked 19 1044191 = true := by decide +kernel
theorem v522095 : checked 18 522095 = true := join 18 522095 (by decide +kernel) v1044190 v1044191
theorem v261047 : checked 17 261047 = true := join 17 261047 (by decide +kernel) v522094 v522095
theorem v130523 : checked 16 130523 = true := join 16 130523 (by decide +kernel) v261046 v261047
theorem v65261 : checked 15 65261 = true := join 15 65261 (by decide +kernel) v130522 v130523
theorem v32630 : checked 14 32630 = true := join 14 32630 (by decide +kernel) v65260 v65261
theorem v65262 : checked 15 65262 = true := by decide +kernel
theorem v130526 : checked 16 130526 = true := by decide +kernel
theorem v522108 : checked 18 522108 = true := by decide +kernel
theorem v1044218 : checked 19 1044218 = true := by decide +kernel
theorem v2088438 : checked 20 2088438 = true := by decide +kernel
theorem v4176878 : checked 21 4176878 = true := by decide +kernel
theorem v8353758 : checked 22 8353758 = true := by decide +kernel
theorem v16707518 : checked 23 16707518 = true := by decide +kernel
theorem v33415038 : checked 24 33415038 = true := by decide +kernel
theorem v66830078 : checked 25 66830078 = true := by decide +kernel
theorem v66830079 : checked 25 66830079 = true := by decide +kernel
theorem v33415039 : checked 24 33415039 = true := join 24 33415039 (by decide +kernel) v66830078 v66830079
theorem v16707519 : checked 23 16707519 = true := join 23 16707519 (by decide +kernel) v33415038 v33415039
theorem v8353759 : checked 22 8353759 = true := join 22 8353759 (by decide +kernel) v16707518 v16707519
theorem v4176879 : checked 21 4176879 = true := join 21 4176879 (by decide +kernel) v8353758 v8353759
theorem v2088439 : checked 20 2088439 = true := join 20 2088439 (by decide +kernel) v4176878 v4176879
theorem v1044219 : checked 19 1044219 = true := join 19 1044219 (by decide +kernel) v2088438 v2088439
theorem v522109 : checked 18 522109 = true := join 18 522109 (by decide +kernel) v1044218 v1044219
theorem v261054 : checked 17 261054 = true := join 17 261054 (by decide +kernel) v522108 v522109
theorem v522110 : checked 18 522110 = true := by decide +kernel
theorem v1044222 : checked 19 1044222 = true := by decide +kernel
theorem v2088446 : checked 20 2088446 = true := by decide +kernel
theorem v4176894 : checked 21 4176894 = true := by decide +kernel
theorem v8353790 : checked 22 8353790 = true := by decide +kernel
theorem v16707582 : checked 23 16707582 = true := by decide +kernel
theorem v33415166 : checked 24 33415166 = true := by decide +kernel
theorem v66830334 : checked 25 66830334 = true := by decide +kernel
theorem v133660670 : checked 26 133660670 = true := by decide +kernel
theorem v267321342 : checked 27 267321342 = true := by decide +kernel
theorem v534642686 : checked 28 534642686 = true := by decide +kernel
theorem v1069285374 : checked 29 1069285374 = true := by decide +kernel
theorem v2138570750 : checked 30 2138570750 = true := by decide +kernel
theorem v4277141502 : checked 31 4277141502 = true := by decide +kernel
theorem v8554283006 : checked 32 8554283006 = true := by decide +kernel
theorem v17108566014 : checked 33 17108566014 = true := by decide +kernel
theorem v34217132030 : checked 34 34217132030 = true := by decide +kernel
theorem v68434264062 : checked 35 68434264062 = true := by decide +kernel
theorem v136868528126 : checked 36 136868528126 = true := by decide +kernel
theorem v273737056254 : checked 37 273737056254 = true := by decide +kernel
theorem v547474112510 : checked 38 547474112510 = true := by decide +kernel
theorem v1094948225022 : checked 39 1094948225022 = true := by decide +kernel
theorem v2189896450046 : checked 40 2189896450046 = true := by decide +kernel
theorem v4379792900094 : checked 41 4379792900094 = true := by decide +kernel
theorem v8759585800190 : checked 42 8759585800190 = true := by decide +kernel
theorem v17519171600382 : checked 43 17519171600382 = true := by decide +kernel
theorem v35038343200766 : checked 44 35038343200766 = true := by decide +kernel
theorem v70076686401534 : checked 45 70076686401534 = true := by decide +kernel
theorem v140153372803070 : checked 46 140153372803070 = true := by decide +kernel
theorem v140153372803071 : checked 46 140153372803071 = true := by decide +kernel
theorem v70076686401535 : checked 45 70076686401535 = true := join 45 70076686401535 (by decide +kernel) v140153372803070 v140153372803071
theorem v35038343200767 : checked 44 35038343200767 = true := join 44 35038343200767 (by decide +kernel) v70076686401534 v70076686401535
theorem v17519171600383 : checked 43 17519171600383 = true := join 43 17519171600383 (by decide +kernel) v35038343200766 v35038343200767
theorem v8759585800191 : checked 42 8759585800191 = true := join 42 8759585800191 (by decide +kernel) v17519171600382 v17519171600383
theorem v4379792900095 : checked 41 4379792900095 = true := join 41 4379792900095 (by decide +kernel) v8759585800190 v8759585800191
theorem v2189896450047 : checked 40 2189896450047 = true := join 40 2189896450047 (by decide +kernel) v4379792900094 v4379792900095
theorem v1094948225023 : checked 39 1094948225023 = true := join 39 1094948225023 (by decide +kernel) v2189896450046 v2189896450047
theorem v547474112511 : checked 38 547474112511 = true := join 38 547474112511 (by decide +kernel) v1094948225022 v1094948225023
theorem v273737056255 : checked 37 273737056255 = true := join 37 273737056255 (by decide +kernel) v547474112510 v547474112511
theorem v136868528127 : checked 36 136868528127 = true := join 36 136868528127 (by decide +kernel) v273737056254 v273737056255
theorem v68434264063 : checked 35 68434264063 = true := join 35 68434264063 (by decide +kernel) v136868528126 v136868528127
theorem v34217132031 : checked 34 34217132031 = true := join 34 34217132031 (by decide +kernel) v68434264062 v68434264063
theorem v17108566015 : checked 33 17108566015 = true := join 33 17108566015 (by decide +kernel) v34217132030 v34217132031
theorem v8554283007 : checked 32 8554283007 = true := join 32 8554283007 (by decide +kernel) v17108566014 v17108566015
theorem v4277141503 : checked 31 4277141503 = true := join 31 4277141503 (by decide +kernel) v8554283006 v8554283007
theorem v2138570751 : checked 30 2138570751 = true := join 30 2138570751 (by decide +kernel) v4277141502 v4277141503
theorem v1069285375 : checked 29 1069285375 = true := join 29 1069285375 (by decide +kernel) v2138570750 v2138570751
theorem v534642687 : checked 28 534642687 = true := join 28 534642687 (by decide +kernel) v1069285374 v1069285375
theorem v267321343 : checked 27 267321343 = true := join 27 267321343 (by decide +kernel) v534642686 v534642687
theorem v133660671 : checked 26 133660671 = true := join 26 133660671 (by decide +kernel) v267321342 v267321343
theorem v66830335 : checked 25 66830335 = true := join 25 66830335 (by decide +kernel) v133660670 v133660671
theorem v33415167 : checked 24 33415167 = true := join 24 33415167 (by decide +kernel) v66830334 v66830335
theorem v16707583 : checked 23 16707583 = true := join 23 16707583 (by decide +kernel) v33415166 v33415167
theorem v8353791 : checked 22 8353791 = true := join 22 8353791 (by decide +kernel) v16707582 v16707583
theorem v4176895 : checked 21 4176895 = true := join 21 4176895 (by decide +kernel) v8353790 v8353791
theorem v2088447 : checked 20 2088447 = true := join 20 2088447 (by decide +kernel) v4176894 v4176895
theorem v1044223 : checked 19 1044223 = true := join 19 1044223 (by decide +kernel) v2088446 v2088447
theorem v522111 : checked 18 522111 = true := join 18 522111 (by decide +kernel) v1044222 v1044223
theorem v261055 : checked 17 261055 = true := join 17 261055 (by decide +kernel) v522110 v522111
theorem v130527 : checked 16 130527 = true := join 16 130527 (by decide +kernel) v261054 v261055
theorem v65263 : checked 15 65263 = true := join 15 65263 (by decide +kernel) v130526 v130527
theorem v32631 : checked 14 32631 = true := join 14 32631 (by decide +kernel) v65262 v65263
theorem v16315 : checked 13 16315 = true := join 13 16315 (by decide +kernel) v32630 v32631
theorem v8157 : checked 12 8157 = true := join 12 8157 (by decide +kernel) v16314 v16315
theorem v4078 : checked 11 4078 = true := join 11 4078 (by decide +kernel) v8156 v8157
theorem v32632 : checked 14 32632 = true := by decide +kernel
theorem v65266 : checked 15 65266 = true := by decide +kernel
theorem v130534 : checked 16 130534 = true := by decide +kernel
theorem v130535 : checked 16 130535 = true := by decide +kernel
theorem v65267 : checked 15 65267 = true := join 15 65267 (by decide +kernel) v130534 v130535
theorem v32633 : checked 14 32633 = true := join 14 32633 (by decide +kernel) v65266 v65267
theorem v16316 : checked 13 16316 = true := join 13 16316 (by decide +kernel) v32632 v32633
theorem v65268 : checked 15 65268 = true := by decide +kernel
theorem v130538 : checked 16 130538 = true := by decide +kernel
theorem v130539 : checked 16 130539 = true := by decide +kernel
theorem v65269 : checked 15 65269 = true := join 15 65269 (by decide +kernel) v130538 v130539
theorem v32634 : checked 14 32634 = true := join 14 32634 (by decide +kernel) v65268 v65269
theorem v65270 : checked 15 65270 = true := by decide +kernel
theorem v130542 : checked 16 130542 = true := by decide +kernel
theorem v522172 : checked 18 522172 = true := by decide +kernel
theorem v1044346 : checked 19 1044346 = true := by decide +kernel
theorem v2088694 : checked 20 2088694 = true := by decide +kernel
theorem v4177390 : checked 21 4177390 = true := by decide +kernel
theorem v8354782 : checked 22 8354782 = true := by decide +kernel
theorem v16709566 : checked 23 16709566 = true := by decide +kernel
theorem v33419134 : checked 24 33419134 = true := by decide +kernel
theorem v66838270 : checked 25 66838270 = true := by decide +kernel
theorem v133676542 : checked 26 133676542 = true := by decide +kernel
theorem v267353086 : checked 27 267353086 = true := by decide +kernel
theorem v534706174 : checked 28 534706174 = true := by decide +kernel
theorem v1069412350 : checked 29 1069412350 = true := by decide +kernel
theorem v1069412351 : checked 29 1069412351 = true := by decide +kernel
theorem v534706175 : checked 28 534706175 = true := join 28 534706175 (by decide +kernel) v1069412350 v1069412351
theorem v267353087 : checked 27 267353087 = true := join 27 267353087 (by decide +kernel) v534706174 v534706175
theorem v133676543 : checked 26 133676543 = true := join 26 133676543 (by decide +kernel) v267353086 v267353087
theorem v66838271 : checked 25 66838271 = true := join 25 66838271 (by decide +kernel) v133676542 v133676543
theorem v33419135 : checked 24 33419135 = true := join 24 33419135 (by decide +kernel) v66838270 v66838271
theorem v16709567 : checked 23 16709567 = true := join 23 16709567 (by decide +kernel) v33419134 v33419135
theorem v8354783 : checked 22 8354783 = true := join 22 8354783 (by decide +kernel) v16709566 v16709567
theorem v4177391 : checked 21 4177391 = true := join 21 4177391 (by decide +kernel) v8354782 v8354783
theorem v2088695 : checked 20 2088695 = true := join 20 2088695 (by decide +kernel) v4177390 v4177391
theorem v1044347 : checked 19 1044347 = true := join 19 1044347 (by decide +kernel) v2088694 v2088695
theorem v522173 : checked 18 522173 = true := join 18 522173 (by decide +kernel) v1044346 v1044347
theorem v261086 : checked 17 261086 = true := join 17 261086 (by decide +kernel) v522172 v522173
theorem v522174 : checked 18 522174 = true := by decide +kernel
theorem v1044350 : checked 19 1044350 = true := by decide +kernel
theorem v2088702 : checked 20 2088702 = true := by decide +kernel
theorem v4177406 : checked 21 4177406 = true := by decide +kernel
theorem v8354814 : checked 22 8354814 = true := by decide +kernel
theorem v16709630 : checked 23 16709630 = true := by decide +kernel
theorem v33419262 : checked 24 33419262 = true := by decide +kernel
theorem v66838526 : checked 25 66838526 = true := by decide +kernel
theorem v133677054 : checked 26 133677054 = true := by decide +kernel
theorem v267354110 : checked 27 267354110 = true := by decide +kernel
theorem v534708222 : checked 28 534708222 = true := by decide +kernel
theorem v1069416446 : checked 29 1069416446 = true := by decide +kernel
theorem v2138832894 : checked 30 2138832894 = true := by decide +kernel
theorem v4277665790 : checked 31 4277665790 = true := by decide +kernel
theorem v8555331582 : checked 32 8555331582 = true := by decide +kernel
theorem v17110663166 : checked 33 17110663166 = true := by decide +kernel
theorem v34221326334 : checked 34 34221326334 = true := by decide +kernel
theorem v68442652670 : checked 35 68442652670 = true := by decide +kernel
theorem v136885305342 : checked 36 136885305342 = true := by decide +kernel
theorem v273770610686 : checked 37 273770610686 = true := by decide +kernel
theorem v547541221374 : checked 38 547541221374 = true := by decide +kernel
theorem v1095082442750 : checked 39 1095082442750 = true := by decide +kernel
theorem v2190164885502 : checked 40 2190164885502 = true := by decide +kernel
theorem v4380329771006 : checked 41 4380329771006 = true := by decide +kernel
theorem v8760659542014 : checked 42 8760659542014 = true := by decide +kernel
theorem v17521319084030 : checked 43 17521319084030 = true := by decide +kernel
theorem v17521319084031 : checked 43 17521319084031 = true := by decide +kernel
theorem v8760659542015 : checked 42 8760659542015 = true := join 42 8760659542015 (by decide +kernel) v17521319084030 v17521319084031
theorem v4380329771007 : checked 41 4380329771007 = true := join 41 4380329771007 (by decide +kernel) v8760659542014 v8760659542015
theorem v2190164885503 : checked 40 2190164885503 = true := join 40 2190164885503 (by decide +kernel) v4380329771006 v4380329771007
theorem v1095082442751 : checked 39 1095082442751 = true := join 39 1095082442751 (by decide +kernel) v2190164885502 v2190164885503
theorem v547541221375 : checked 38 547541221375 = true := join 38 547541221375 (by decide +kernel) v1095082442750 v1095082442751
theorem v273770610687 : checked 37 273770610687 = true := join 37 273770610687 (by decide +kernel) v547541221374 v547541221375
theorem v136885305343 : checked 36 136885305343 = true := join 36 136885305343 (by decide +kernel) v273770610686 v273770610687
theorem v68442652671 : checked 35 68442652671 = true := join 35 68442652671 (by decide +kernel) v136885305342 v136885305343
theorem v34221326335 : checked 34 34221326335 = true := join 34 34221326335 (by decide +kernel) v68442652670 v68442652671
theorem v17110663167 : checked 33 17110663167 = true := join 33 17110663167 (by decide +kernel) v34221326334 v34221326335
theorem v8555331583 : checked 32 8555331583 = true := join 32 8555331583 (by decide +kernel) v17110663166 v17110663167
theorem v4277665791 : checked 31 4277665791 = true := join 31 4277665791 (by decide +kernel) v8555331582 v8555331583
theorem v2138832895 : checked 30 2138832895 = true := join 30 2138832895 (by decide +kernel) v4277665790 v4277665791
theorem v1069416447 : checked 29 1069416447 = true := join 29 1069416447 (by decide +kernel) v2138832894 v2138832895
theorem v534708223 : checked 28 534708223 = true := join 28 534708223 (by decide +kernel) v1069416446 v1069416447
theorem v267354111 : checked 27 267354111 = true := join 27 267354111 (by decide +kernel) v534708222 v534708223
theorem v133677055 : checked 26 133677055 = true := join 26 133677055 (by decide +kernel) v267354110 v267354111
theorem v66838527 : checked 25 66838527 = true := join 25 66838527 (by decide +kernel) v133677054 v133677055
theorem v33419263 : checked 24 33419263 = true := join 24 33419263 (by decide +kernel) v66838526 v66838527
theorem v16709631 : checked 23 16709631 = true := join 23 16709631 (by decide +kernel) v33419262 v33419263
theorem v8354815 : checked 22 8354815 = true := join 22 8354815 (by decide +kernel) v16709630 v16709631
theorem v4177407 : checked 21 4177407 = true := join 21 4177407 (by decide +kernel) v8354814 v8354815
theorem v2088703 : checked 20 2088703 = true := join 20 2088703 (by decide +kernel) v4177406 v4177407
theorem v1044351 : checked 19 1044351 = true := join 19 1044351 (by decide +kernel) v2088702 v2088703
theorem v522175 : checked 18 522175 = true := join 18 522175 (by decide +kernel) v1044350 v1044351
theorem v261087 : checked 17 261087 = true := join 17 261087 (by decide +kernel) v522174 v522175
theorem v130543 : checked 16 130543 = true := join 16 130543 (by decide +kernel) v261086 v261087
theorem v65271 : checked 15 65271 = true := join 15 65271 (by decide +kernel) v130542 v130543
theorem v32635 : checked 14 32635 = true := join 14 32635 (by decide +kernel) v65270 v65271
theorem v16317 : checked 13 16317 = true := join 13 16317 (by decide +kernel) v32634 v32635
theorem v8158 : checked 12 8158 = true := join 12 8158 (by decide +kernel) v16316 v16317

end Erdos789
