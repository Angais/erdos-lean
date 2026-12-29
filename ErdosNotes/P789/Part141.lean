import ErdosNotes.P789.Input

set_option maxRecDepth 8192
set_option maxHeartbeats 0
namespace Erdos789

theorem v2147475452 : checked 30 2147475452 = true := by decide +kernel
theorem v4294950906 : checked 31 4294950906 = true := by decide +kernel
theorem v8589901814 : checked 32 8589901814 = true := by decide +kernel
theorem v17179803630 : checked 33 17179803630 = true := by decide +kernel
theorem v34359607262 : checked 34 34359607262 = true := by decide +kernel
theorem v68719214526 : checked 35 68719214526 = true := by decide +kernel
theorem v137438429054 : checked 36 137438429054 = true := by decide +kernel
theorem v274876858110 : checked 37 274876858110 = true := by decide +kernel
theorem v549753716222 : checked 38 549753716222 = true := by decide +kernel
theorem v1099507432446 : checked 39 1099507432446 = true := by decide +kernel
theorem v2199014864894 : checked 40 2199014864894 = true := by decide +kernel
theorem v4398029729790 : checked 41 4398029729790 = true := by decide +kernel
theorem v8796059459582 : checked 42 8796059459582 = true := by decide +kernel
theorem v17592118919166 : checked 43 17592118919166 = true := by decide +kernel
theorem v17592118919167 : checked 43 17592118919167 = true := by decide +kernel
theorem v8796059459583 : checked 42 8796059459583 = true := join 42 8796059459583 (by decide +kernel) v17592118919166 v17592118919167
theorem v4398029729791 : checked 41 4398029729791 = true := join 41 4398029729791 (by decide +kernel) v8796059459582 v8796059459583
theorem v2199014864895 : checked 40 2199014864895 = true := join 40 2199014864895 (by decide +kernel) v4398029729790 v4398029729791
theorem v1099507432447 : checked 39 1099507432447 = true := join 39 1099507432447 (by decide +kernel) v2199014864894 v2199014864895
theorem v549753716223 : checked 38 549753716223 = true := join 38 549753716223 (by decide +kernel) v1099507432446 v1099507432447
theorem v274876858111 : checked 37 274876858111 = true := join 37 274876858111 (by decide +kernel) v549753716222 v549753716223
theorem v137438429055 : checked 36 137438429055 = true := join 36 137438429055 (by decide +kernel) v274876858110 v274876858111
theorem v68719214527 : checked 35 68719214527 = true := join 35 68719214527 (by decide +kernel) v137438429054 v137438429055
theorem v34359607263 : checked 34 34359607263 = true := join 34 34359607263 (by decide +kernel) v68719214526 v68719214527
theorem v17179803631 : checked 33 17179803631 = true := join 33 17179803631 (by decide +kernel) v34359607262 v34359607263
theorem v8589901815 : checked 32 8589901815 = true := join 32 8589901815 (by decide +kernel) v17179803630 v17179803631
theorem v4294950907 : checked 31 4294950907 = true := join 31 4294950907 (by decide +kernel) v8589901814 v8589901815
theorem v2147475453 : checked 30 2147475453 = true := join 30 2147475453 (by decide +kernel) v4294950906 v4294950907
theorem v1073737726 : checked 29 1073737726 = true := join 29 1073737726 (by decide +kernel) v2147475452 v2147475453
theorem v4294950908 : checked 31 4294950908 = true := by decide +kernel
theorem v8589901818 : checked 32 8589901818 = true := by decide +kernel
theorem v17179803638 : checked 33 17179803638 = true := by decide +kernel
theorem v34359607278 : checked 34 34359607278 = true := by decide +kernel
theorem v68719214558 : checked 35 68719214558 = true := by decide +kernel
theorem v137438429118 : checked 36 137438429118 = true := by decide +kernel
theorem v274876858238 : checked 37 274876858238 = true := by decide +kernel
theorem v549753716478 : checked 38 549753716478 = true := by decide +kernel
theorem v1099507432958 : checked 39 1099507432958 = true := by decide +kernel
theorem v2199014865918 : checked 40 2199014865918 = true := by decide +kernel
theorem v4398029731838 : checked 41 4398029731838 = true := by decide +kernel
theorem v8796059463678 : checked 42 8796059463678 = true := by decide +kernel
theorem v8796059463679 : checked 42 8796059463679 = true := by decide +kernel
theorem v4398029731839 : checked 41 4398029731839 = true := join 41 4398029731839 (by decide +kernel) v8796059463678 v8796059463679
theorem v2199014865919 : checked 40 2199014865919 = true := join 40 2199014865919 (by decide +kernel) v4398029731838 v4398029731839
theorem v1099507432959 : checked 39 1099507432959 = true := join 39 1099507432959 (by decide +kernel) v2199014865918 v2199014865919
theorem v549753716479 : checked 38 549753716479 = true := join 38 549753716479 (by decide +kernel) v1099507432958 v1099507432959
theorem v274876858239 : checked 37 274876858239 = true := join 37 274876858239 (by decide +kernel) v549753716478 v549753716479
theorem v137438429119 : checked 36 137438429119 = true := join 36 137438429119 (by decide +kernel) v274876858238 v274876858239
theorem v68719214559 : checked 35 68719214559 = true := join 35 68719214559 (by decide +kernel) v137438429118 v137438429119
theorem v34359607279 : checked 34 34359607279 = true := join 34 34359607279 (by decide +kernel) v68719214558 v68719214559
theorem v17179803639 : checked 33 17179803639 = true := join 33 17179803639 (by decide +kernel) v34359607278 v34359607279
theorem v8589901819 : checked 32 8589901819 = true := join 32 8589901819 (by decide +kernel) v17179803638 v17179803639
theorem v4294950909 : checked 31 4294950909 = true := join 31 4294950909 (by decide +kernel) v8589901818 v8589901819
theorem v2147475454 : checked 30 2147475454 = true := join 30 2147475454 (by decide +kernel) v4294950908 v4294950909
theorem v8589901820 : checked 32 8589901820 = true := by decide +kernel
theorem v17179803642 : checked 33 17179803642 = true := by decide +kernel
theorem v34359607286 : checked 34 34359607286 = true := by decide +kernel
theorem v68719214574 : checked 35 68719214574 = true := by decide +kernel
theorem v137438429150 : checked 36 137438429150 = true := by decide +kernel
theorem v274876858302 : checked 37 274876858302 = true := by decide +kernel
theorem v549753716606 : checked 38 549753716606 = true := by decide +kernel
theorem v1099507433214 : checked 39 1099507433214 = true := by decide +kernel
theorem v2199014866430 : checked 40 2199014866430 = true := by decide +kernel
theorem v4398029732862 : checked 41 4398029732862 = true := by decide +kernel
theorem v8796059465726 : checked 42 8796059465726 = true := by decide +kernel
theorem v17592118931454 : checked 43 17592118931454 = true := by decide +kernel
theorem v35184237862910 : checked 44 35184237862910 = true := by decide +kernel
theorem v35184237862911 : checked 44 35184237862911 = true := by decide +kernel
theorem v17592118931455 : checked 43 17592118931455 = true := join 43 17592118931455 (by decide +kernel) v35184237862910 v35184237862911
theorem v8796059465727 : checked 42 8796059465727 = true := join 42 8796059465727 (by decide +kernel) v17592118931454 v17592118931455
theorem v4398029732863 : checked 41 4398029732863 = true := join 41 4398029732863 (by decide +kernel) v8796059465726 v8796059465727
theorem v2199014866431 : checked 40 2199014866431 = true := join 40 2199014866431 (by decide +kernel) v4398029732862 v4398029732863
theorem v1099507433215 : checked 39 1099507433215 = true := join 39 1099507433215 (by decide +kernel) v2199014866430 v2199014866431
theorem v549753716607 : checked 38 549753716607 = true := join 38 549753716607 (by decide +kernel) v1099507433214 v1099507433215
theorem v274876858303 : checked 37 274876858303 = true := join 37 274876858303 (by decide +kernel) v549753716606 v549753716607
theorem v137438429151 : checked 36 137438429151 = true := join 36 137438429151 (by decide +kernel) v274876858302 v274876858303
theorem v68719214575 : checked 35 68719214575 = true := join 35 68719214575 (by decide +kernel) v137438429150 v137438429151
theorem v34359607287 : checked 34 34359607287 = true := join 34 34359607287 (by decide +kernel) v68719214574 v68719214575
theorem v17179803643 : checked 33 17179803643 = true := join 33 17179803643 (by decide +kernel) v34359607286 v34359607287
theorem v8589901821 : checked 32 8589901821 = true := join 32 8589901821 (by decide +kernel) v17179803642 v17179803643
theorem v4294950910 : checked 31 4294950910 = true := join 31 4294950910 (by decide +kernel) v8589901820 v8589901821
theorem v17179803644 : checked 33 17179803644 = true := by decide +kernel
theorem v34359607290 : checked 34 34359607290 = true := by decide +kernel
theorem v68719214582 : checked 35 68719214582 = true := by decide +kernel
theorem v137438429166 : checked 36 137438429166 = true := by decide +kernel
theorem v274876858334 : checked 37 274876858334 = true := by decide +kernel
theorem v549753716670 : checked 38 549753716670 = true := by decide +kernel
theorem v1099507433342 : checked 39 1099507433342 = true := by decide +kernel
theorem v2199014866686 : checked 40 2199014866686 = true := by decide +kernel
theorem v4398029733374 : checked 41 4398029733374 = true := by decide +kernel
theorem v8796059466750 : checked 42 8796059466750 = true := by decide +kernel
theorem v8796059466751 : checked 42 8796059466751 = true := by decide +kernel
theorem v4398029733375 : checked 41 4398029733375 = true := join 41 4398029733375 (by decide +kernel) v8796059466750 v8796059466751
theorem v2199014866687 : checked 40 2199014866687 = true := join 40 2199014866687 (by decide +kernel) v4398029733374 v4398029733375
theorem v1099507433343 : checked 39 1099507433343 = true := join 39 1099507433343 (by decide +kernel) v2199014866686 v2199014866687
theorem v549753716671 : checked 38 549753716671 = true := join 38 549753716671 (by decide +kernel) v1099507433342 v1099507433343
theorem v274876858335 : checked 37 274876858335 = true := join 37 274876858335 (by decide +kernel) v549753716670 v549753716671
theorem v137438429167 : checked 36 137438429167 = true := join 36 137438429167 (by decide +kernel) v274876858334 v274876858335
theorem v68719214583 : checked 35 68719214583 = true := join 35 68719214583 (by decide +kernel) v137438429166 v137438429167
theorem v34359607291 : checked 34 34359607291 = true := join 34 34359607291 (by decide +kernel) v68719214582 v68719214583
theorem v17179803645 : checked 33 17179803645 = true := join 33 17179803645 (by decide +kernel) v34359607290 v34359607291
theorem v8589901822 : checked 32 8589901822 = true := join 32 8589901822 (by decide +kernel) v17179803644 v17179803645
theorem v34359607292 : checked 34 34359607292 = true := by decide +kernel
theorem v68719214586 : checked 35 68719214586 = true := by decide +kernel
theorem v137438429174 : checked 36 137438429174 = true := by decide +kernel
theorem v274876858350 : checked 37 274876858350 = true := by decide +kernel
theorem v549753716702 : checked 38 549753716702 = true := by decide +kernel
theorem v1099507433406 : checked 39 1099507433406 = true := by decide +kernel
theorem v2199014866814 : checked 40 2199014866814 = true := by decide +kernel
theorem v4398029733630 : checked 41 4398029733630 = true := by decide +kernel
theorem v8796059467262 : checked 42 8796059467262 = true := by decide +kernel
theorem v17592118934526 : checked 43 17592118934526 = true := by decide +kernel
theorem v17592118934527 : checked 43 17592118934527 = true := by decide +kernel
theorem v8796059467263 : checked 42 8796059467263 = true := join 42 8796059467263 (by decide +kernel) v17592118934526 v17592118934527
theorem v4398029733631 : checked 41 4398029733631 = true := join 41 4398029733631 (by decide +kernel) v8796059467262 v8796059467263
theorem v2199014866815 : checked 40 2199014866815 = true := join 40 2199014866815 (by decide +kernel) v4398029733630 v4398029733631
theorem v1099507433407 : checked 39 1099507433407 = true := join 39 1099507433407 (by decide +kernel) v2199014866814 v2199014866815
theorem v549753716703 : checked 38 549753716703 = true := join 38 549753716703 (by decide +kernel) v1099507433406 v1099507433407
theorem v274876858351 : checked 37 274876858351 = true := join 37 274876858351 (by decide +kernel) v549753716702 v549753716703
theorem v137438429175 : checked 36 137438429175 = true := join 36 137438429175 (by decide +kernel) v274876858350 v274876858351
theorem v68719214587 : checked 35 68719214587 = true := join 35 68719214587 (by decide +kernel) v137438429174 v137438429175
theorem v34359607293 : checked 34 34359607293 = true := join 34 34359607293 (by decide +kernel) v68719214586 v68719214587
theorem v17179803646 : checked 33 17179803646 = true := join 33 17179803646 (by decide +kernel) v34359607292 v34359607293
theorem v68719214588 : checked 35 68719214588 = true := by decide +kernel
theorem v137438429178 : checked 36 137438429178 = true := by decide +kernel
theorem v274876858358 : checked 37 274876858358 = true := by decide +kernel
theorem v549753716718 : checked 38 549753716718 = true := by decide +kernel
theorem v1099507433438 : checked 39 1099507433438 = true := by decide +kernel
theorem v2199014866878 : checked 40 2199014866878 = true := by decide +kernel
theorem v4398029733758 : checked 41 4398029733758 = true := by decide +kernel
theorem v8796059467518 : checked 42 8796059467518 = true := by decide +kernel
theorem v17592118935038 : checked 43 17592118935038 = true := by decide +kernel
theorem v17592118935039 : checked 43 17592118935039 = true := by decide +kernel
theorem v8796059467519 : checked 42 8796059467519 = true := join 42 8796059467519 (by decide +kernel) v17592118935038 v17592118935039
theorem v4398029733759 : checked 41 4398029733759 = true := join 41 4398029733759 (by decide +kernel) v8796059467518 v8796059467519
theorem v2199014866879 : checked 40 2199014866879 = true := join 40 2199014866879 (by decide +kernel) v4398029733758 v4398029733759
theorem v1099507433439 : checked 39 1099507433439 = true := join 39 1099507433439 (by decide +kernel) v2199014866878 v2199014866879
theorem v549753716719 : checked 38 549753716719 = true := join 38 549753716719 (by decide +kernel) v1099507433438 v1099507433439
theorem v274876858359 : checked 37 274876858359 = true := join 37 274876858359 (by decide +kernel) v549753716718 v549753716719
theorem v137438429179 : checked 36 137438429179 = true := join 36 137438429179 (by decide +kernel) v274876858358 v274876858359
theorem v68719214589 : checked 35 68719214589 = true := join 35 68719214589 (by decide +kernel) v137438429178 v137438429179
theorem v34359607294 : checked 34 34359607294 = true := join 34 34359607294 (by decide +kernel) v68719214588 v68719214589
theorem v137438429180 : checked 36 137438429180 = true := by decide +kernel
theorem v274876858362 : checked 37 274876858362 = true := by decide +kernel
theorem v549753716726 : checked 38 549753716726 = true := by decide +kernel
theorem v1099507433454 : checked 39 1099507433454 = true := by decide +kernel
theorem v2199014866910 : checked 40 2199014866910 = true := by decide +kernel
theorem v4398029733822 : checked 41 4398029733822 = true := by decide +kernel
theorem v8796059467646 : checked 42 8796059467646 = true := by decide +kernel
theorem v17592118935294 : checked 43 17592118935294 = true := by decide +kernel
theorem v35184237870590 : checked 44 35184237870590 = true := by decide +kernel
theorem v35184237870591 : checked 44 35184237870591 = true := by decide +kernel
theorem v17592118935295 : checked 43 17592118935295 = true := join 43 17592118935295 (by decide +kernel) v35184237870590 v35184237870591
theorem v8796059467647 : checked 42 8796059467647 = true := join 42 8796059467647 (by decide +kernel) v17592118935294 v17592118935295
theorem v4398029733823 : checked 41 4398029733823 = true := join 41 4398029733823 (by decide +kernel) v8796059467646 v8796059467647
theorem v2199014866911 : checked 40 2199014866911 = true := join 40 2199014866911 (by decide +kernel) v4398029733822 v4398029733823
theorem v1099507433455 : checked 39 1099507433455 = true := join 39 1099507433455 (by decide +kernel) v2199014866910 v2199014866911
theorem v549753716727 : checked 38 549753716727 = true := join 38 549753716727 (by decide +kernel) v1099507433454 v1099507433455
theorem v274876858363 : checked 37 274876858363 = true := join 37 274876858363 (by decide +kernel) v549753716726 v549753716727
theorem v137438429181 : checked 36 137438429181 = true := join 36 137438429181 (by decide +kernel) v274876858362 v274876858363
theorem v68719214590 : checked 35 68719214590 = true := join 35 68719214590 (by decide +kernel) v137438429180 v137438429181
theorem v274876858364 : checked 37 274876858364 = true := by decide +kernel
theorem v549753716730 : checked 38 549753716730 = true := by decide +kernel
theorem v1099507433462 : checked 39 1099507433462 = true := by decide +kernel
theorem v2199014866926 : checked 40 2199014866926 = true := by decide +kernel
theorem v4398029733854 : checked 41 4398029733854 = true := by decide +kernel
theorem v4398029733855 : checked 41 4398029733855 = true := by decide +kernel
theorem v2199014866927 : checked 40 2199014866927 = true := join 40 2199014866927 (by decide +kernel) v4398029733854 v4398029733855
theorem v1099507433463 : checked 39 1099507433463 = true := join 39 1099507433463 (by decide +kernel) v2199014866926 v2199014866927
theorem v549753716731 : checked 38 549753716731 = true := join 38 549753716731 (by decide +kernel) v1099507433462 v1099507433463
theorem v274876858365 : checked 37 274876858365 = true := join 37 274876858365 (by decide +kernel) v549753716730 v549753716731
theorem v137438429182 : checked 36 137438429182 = true := join 36 137438429182 (by decide +kernel) v274876858364 v274876858365
theorem v549753716732 : checked 38 549753716732 = true := by decide +kernel
theorem v1099507433466 : checked 39 1099507433466 = true := by decide +kernel
theorem v2199014866934 : checked 40 2199014866934 = true := by decide +kernel
theorem v4398029733870 : checked 41 4398029733870 = true := by decide +kernel
theorem v4398029733871 : checked 41 4398029733871 = true := by decide +kernel
theorem v2199014866935 : checked 40 2199014866935 = true := join 40 2199014866935 (by decide +kernel) v4398029733870 v4398029733871
theorem v1099507433467 : checked 39 1099507433467 = true := join 39 1099507433467 (by decide +kernel) v2199014866934 v2199014866935
theorem v549753716733 : checked 38 549753716733 = true := join 38 549753716733 (by decide +kernel) v1099507433466 v1099507433467
theorem v274876858366 : checked 37 274876858366 = true := join 37 274876858366 (by decide +kernel) v549753716732 v549753716733
theorem v1099507433468 : checked 39 1099507433468 = true := by decide +kernel
theorem v2199014866938 : checked 40 2199014866938 = true := by decide +kernel
theorem v4398029733878 : checked 41 4398029733878 = true := by decide +kernel
theorem v8796059467758 : checked 42 8796059467758 = true := by decide +kernel
theorem v8796059467759 : checked 42 8796059467759 = true := by decide +kernel
theorem v4398029733879 : checked 41 4398029733879 = true := join 41 4398029733879 (by decide +kernel) v8796059467758 v8796059467759
theorem v2199014866939 : checked 40 2199014866939 = true := join 40 2199014866939 (by decide +kernel) v4398029733878 v4398029733879
theorem v1099507433469 : checked 39 1099507433469 = true := join 39 1099507433469 (by decide +kernel) v2199014866938 v2199014866939
theorem v549753716734 : checked 38 549753716734 = true := join 38 549753716734 (by decide +kernel) v1099507433468 v1099507433469
theorem v2199014866940 : checked 40 2199014866940 = true := by decide +kernel
theorem v4398029733882 : checked 41 4398029733882 = true := by decide +kernel
theorem v8796059467766 : checked 42 8796059467766 = true := by decide +kernel
theorem v8796059467767 : checked 42 8796059467767 = true := by decide +kernel
theorem v4398029733883 : checked 41 4398029733883 = true := join 41 4398029733883 (by decide +kernel) v8796059467766 v8796059467767
theorem v2199014866941 : checked 40 2199014866941 = true := join 40 2199014866941 (by decide +kernel) v4398029733882 v4398029733883
theorem v1099507433470 : checked 39 1099507433470 = true := join 39 1099507433470 (by decide +kernel) v2199014866940 v2199014866941
theorem v4398029733884 : checked 41 4398029733884 = true := by decide +kernel
theorem v8796059467770 : checked 42 8796059467770 = true := by decide +kernel
theorem v17592118935542 : checked 43 17592118935542 = true := by decide +kernel
theorem v17592118935543 : checked 43 17592118935543 = true := by decide +kernel
theorem v8796059467771 : checked 42 8796059467771 = true := join 42 8796059467771 (by decide +kernel) v17592118935542 v17592118935543
theorem v4398029733885 : checked 41 4398029733885 = true := join 41 4398029733885 (by decide +kernel) v8796059467770 v8796059467771
theorem v2199014866942 : checked 40 2199014866942 = true := join 40 2199014866942 (by decide +kernel) v4398029733884 v4398029733885
theorem v8796059467772 : checked 42 8796059467772 = true := by decide +kernel
theorem v8796059467773 : checked 42 8796059467773 = true := by decide +kernel
theorem v4398029733886 : checked 41 4398029733886 = true := join 41 4398029733886 (by decide +kernel) v8796059467772 v8796059467773
theorem v17592118935548 : checked 43 17592118935548 = true := by decide +kernel
theorem v35184237871098 : checked 44 35184237871098 = true := by decide +kernel
theorem v70368475742198 : checked 45 70368475742198 = true := by decide +kernel
theorem v140736951484398 : checked 46 140736951484398 = true := by decide +kernel
theorem v140736951484399 : checked 46 140736951484399 = true := by decide +kernel
theorem v70368475742199 : checked 45 70368475742199 = true := join 45 70368475742199 (by decide +kernel) v140736951484398 v140736951484399
theorem v35184237871099 : checked 44 35184237871099 = true := join 44 35184237871099 (by decide +kernel) v70368475742198 v70368475742199
theorem v17592118935549 : checked 43 17592118935549 = true := join 43 17592118935549 (by decide +kernel) v35184237871098 v35184237871099
theorem v8796059467774 : checked 42 8796059467774 = true := join 42 8796059467774 (by decide +kernel) v17592118935548 v17592118935549
theorem v17592118935550 : checked 43 17592118935550 = true := by decide +kernel
theorem v35184237871102 : checked 44 35184237871102 = true := by decide +kernel
theorem v70368475742206 : checked 45 70368475742206 = true := by decide +kernel
theorem v140736951484414 : checked 46 140736951484414 = true := by decide +kernel
theorem v281473902968830 : checked 47 281473902968830 = true := by decide +kernel
theorem v562947805937662 : checked 48 562947805937662 = true := by decide +kernel
theorem v1125895611875326 : checked 49 1125895611875326 = true := by decide +kernel
theorem v2251791223750654 : checked 50 2251791223750654 = true := by decide +kernel
theorem v4503582447501310 : checked 51 4503582447501310 = true := by decide +kernel
theorem v9007164895002622 : checked 52 9007164895002622 = true := by decide +kernel
theorem v18014329790005246 : checked 53 18014329790005246 = true := by decide +kernel
theorem v36028659580010494 : checked 54 36028659580010494 = true := by decide +kernel
theorem v36028659580010495 : checked 54 36028659580010495 = true := by decide +kernel
theorem v18014329790005247 : checked 53 18014329790005247 = true := join 53 18014329790005247 (by decide +kernel) v36028659580010494 v36028659580010495
theorem v9007164895002623 : checked 52 9007164895002623 = true := join 52 9007164895002623 (by decide +kernel) v18014329790005246 v18014329790005247
theorem v4503582447501311 : checked 51 4503582447501311 = true := join 51 4503582447501311 (by decide +kernel) v9007164895002622 v9007164895002623
theorem v2251791223750655 : checked 50 2251791223750655 = true := join 50 2251791223750655 (by decide +kernel) v4503582447501310 v4503582447501311
theorem v1125895611875327 : checked 49 1125895611875327 = true := join 49 1125895611875327 (by decide +kernel) v2251791223750654 v2251791223750655
theorem v562947805937663 : checked 48 562947805937663 = true := join 48 562947805937663 (by decide +kernel) v1125895611875326 v1125895611875327
theorem v281473902968831 : checked 47 281473902968831 = true := join 47 281473902968831 (by decide +kernel) v562947805937662 v562947805937663
theorem v140736951484415 : checked 46 140736951484415 = true := join 46 140736951484415 (by decide +kernel) v281473902968830 v281473902968831
theorem v70368475742207 : checked 45 70368475742207 = true := join 45 70368475742207 (by decide +kernel) v140736951484414 v140736951484415
theorem v35184237871103 : checked 44 35184237871103 = true := join 44 35184237871103 (by decide +kernel) v70368475742206 v70368475742207
theorem v17592118935551 : checked 43 17592118935551 = true := join 43 17592118935551 (by decide +kernel) v35184237871102 v35184237871103
theorem v8796059467775 : checked 42 8796059467775 = true := join 42 8796059467775 (by decide +kernel) v17592118935550 v17592118935551
theorem v4398029733887 : checked 41 4398029733887 = true := join 41 4398029733887 (by decide +kernel) v8796059467774 v8796059467775
theorem v2199014866943 : checked 40 2199014866943 = true := join 40 2199014866943 (by decide +kernel) v4398029733886 v4398029733887
theorem v1099507433471 : checked 39 1099507433471 = true := join 39 1099507433471 (by decide +kernel) v2199014866942 v2199014866943
theorem v549753716735 : checked 38 549753716735 = true := join 38 549753716735 (by decide +kernel) v1099507433470 v1099507433471
theorem v274876858367 : checked 37 274876858367 = true := join 37 274876858367 (by decide +kernel) v549753716734 v549753716735
theorem v137438429183 : checked 36 137438429183 = true := join 36 137438429183 (by decide +kernel) v274876858366 v274876858367
theorem v68719214591 : checked 35 68719214591 = true := join 35 68719214591 (by decide +kernel) v137438429182 v137438429183
theorem v34359607295 : checked 34 34359607295 = true := join 34 34359607295 (by decide +kernel) v68719214590 v68719214591
theorem v17179803647 : checked 33 17179803647 = true := join 33 17179803647 (by decide +kernel) v34359607294 v34359607295
theorem v8589901823 : checked 32 8589901823 = true := join 32 8589901823 (by decide +kernel) v17179803646 v17179803647
theorem v4294950911 : checked 31 4294950911 = true := join 31 4294950911 (by decide +kernel) v8589901822 v8589901823
theorem v2147475455 : checked 30 2147475455 = true := join 30 2147475455 (by decide +kernel) v4294950910 v4294950911
theorem v1073737727 : checked 29 1073737727 = true := join 29 1073737727 (by decide +kernel) v2147475454 v2147475455
theorem v2097144 : checked 20 2097144 = true := by decide +kernel
theorem v4194290 : checked 21 4194290 = true := by decide +kernel
theorem v8388582 : checked 22 8388582 = true := by decide +kernel
theorem v16777166 : checked 23 16777166 = true := by decide +kernel
theorem v33554334 : checked 24 33554334 = true := by decide +kernel
theorem v67108670 : checked 25 67108670 = true := by decide +kernel
theorem v134217342 : checked 26 134217342 = true := by decide +kernel
theorem v268434686 : checked 27 268434686 = true := by decide +kernel
theorem v536869374 : checked 28 536869374 = true := by decide +kernel
theorem v1073738750 : checked 29 1073738750 = true := by decide +kernel
theorem v2147477502 : checked 30 2147477502 = true := by decide +kernel
theorem v4294955006 : checked 31 4294955006 = true := by decide +kernel
theorem v8589910014 : checked 32 8589910014 = true := by decide +kernel
theorem v17179820030 : checked 33 17179820030 = true := by decide +kernel
theorem v34359640062 : checked 34 34359640062 = true := by decide +kernel
theorem v68719280126 : checked 35 68719280126 = true := by decide +kernel
theorem v137438560254 : checked 36 137438560254 = true := by decide +kernel
theorem v274877120510 : checked 37 274877120510 = true := by decide +kernel
theorem v549754241022 : checked 38 549754241022 = true := by decide +kernel
theorem v1099508482046 : checked 39 1099508482046 = true := by decide +kernel
theorem v2199016964094 : checked 40 2199016964094 = true := by decide +kernel
theorem v2199016964095 : checked 40 2199016964095 = true := by decide +kernel
theorem v1099508482047 : checked 39 1099508482047 = true := join 39 1099508482047 (by decide +kernel) v2199016964094 v2199016964095
theorem v549754241023 : checked 38 549754241023 = true := join 38 549754241023 (by decide +kernel) v1099508482046 v1099508482047
theorem v274877120511 : checked 37 274877120511 = true := join 37 274877120511 (by decide +kernel) v549754241022 v549754241023
theorem v137438560255 : checked 36 137438560255 = true := join 36 137438560255 (by decide +kernel) v274877120510 v274877120511
theorem v68719280127 : checked 35 68719280127 = true := join 35 68719280127 (by decide +kernel) v137438560254 v137438560255
theorem v34359640063 : checked 34 34359640063 = true := join 34 34359640063 (by decide +kernel) v68719280126 v68719280127
theorem v17179820031 : checked 33 17179820031 = true := join 33 17179820031 (by decide +kernel) v34359640062 v34359640063
theorem v8589910015 : checked 32 8589910015 = true := join 32 8589910015 (by decide +kernel) v17179820030 v17179820031
theorem v4294955007 : checked 31 4294955007 = true := join 31 4294955007 (by decide +kernel) v8589910014 v8589910015
theorem v2147477503 : checked 30 2147477503 = true := join 30 2147477503 (by decide +kernel) v4294955006 v4294955007
theorem v1073738751 : checked 29 1073738751 = true := join 29 1073738751 (by decide +kernel) v2147477502 v2147477503
theorem v536869375 : checked 28 536869375 = true := join 28 536869375 (by decide +kernel) v1073738750 v1073738751
theorem v268434687 : checked 27 268434687 = true := join 27 268434687 (by decide +kernel) v536869374 v536869375
theorem v134217343 : checked 26 134217343 = true := join 26 134217343 (by decide +kernel) v268434686 v268434687
theorem v67108671 : checked 25 67108671 = true := join 25 67108671 (by decide +kernel) v134217342 v134217343
theorem v33554335 : checked 24 33554335 = true := join 24 33554335 (by decide +kernel) v67108670 v67108671
theorem v16777167 : checked 23 16777167 = true := join 23 16777167 (by decide +kernel) v33554334 v33554335
theorem v8388583 : checked 22 8388583 = true := join 22 8388583 (by decide +kernel) v16777166 v16777167
theorem v4194291 : checked 21 4194291 = true := join 21 4194291 (by decide +kernel) v8388582 v8388583
theorem v2097145 : checked 20 2097145 = true := join 20 2097145 (by decide +kernel) v4194290 v4194291
theorem v1048572 : checked 19 1048572 = true := join 19 1048572 (by decide +kernel) v2097144 v2097145

end Erdos789
