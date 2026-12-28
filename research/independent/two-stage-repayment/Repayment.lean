import Std
namespace Fiber
abbrev State := Nat × Nat
def H (p : Nat) : Nat := if p = 3 ∨ p = 6 then 1 else 0
def step (s : State) : State :=
  (((if s.1 % 2 = H s.2 then 3 else 1) * s.1 + s.1 % 2) / 2, (s.2+1)%7)
def run : Nat → State → State
  | 0, s => s
  | n+1, s => run n (step s)
def B (t : Nat) : State := (6*t,1)
theorem join (a b : Nat) (s : State) :
    run (a+b) s = run b (run a s) := by
  induction a generalizing s with
  | zero => simp [run]
  | succ n ih => rw [Nat.succ_add]; exact ih (step s)
end Fiber

open Fiber
attribute [irreducible] Fiber.run
namespace Repayment
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192
private theorem s2_0 (v : Nat) : step (206158430208*v+717226098,1) = (309237645312*v+1075839147,2) := by
  have e : (206158430208*v+717226098)%2 = 0 := by omega
  have hh : H 1 = 0 := by decide
  unfold step
  simp only [hh,e]
  rw [if_true]
  congr 1
  omega
private theorem s2_1 (v : Nat) : step (309237645312*v+1075839147,2) = (154618822656*v+537919574,3) := by
  have e : (309237645312*v+1075839147)%2 = 1 := by omega
  have hh : H 2 = 0 := by decide
  unfold step
  simp only [hh,e]
  rw [if_neg (by decide : ¬ (1 = 0))]
  congr 1
  omega
private theorem s2_2 (v : Nat) : step (154618822656*v+537919574,3) = (77309411328*v+268959787,4) := by
  have e : (154618822656*v+537919574)%2 = 0 := by omega
  have hh : H 3 = 1 := by decide
  unfold step
  simp only [hh,e]
  rw [if_neg (by decide : ¬ (0 = 1))]
  congr 1
  omega
private theorem s2_3 (v : Nat) : step (77309411328*v+268959787,4) = (38654705664*v+134479894,5) := by
  have e : (77309411328*v+268959787)%2 = 1 := by omega
  have hh : H 4 = 0 := by decide
  unfold step
  simp only [hh,e]
  rw [if_neg (by decide : ¬ (1 = 0))]
  congr 1
  omega
private theorem s2_4 (v : Nat) : step (38654705664*v+134479894,5) = (57982058496*v+201719841,6) := by
  have e : (38654705664*v+134479894)%2 = 0 := by omega
  have hh : H 5 = 0 := by decide
  unfold step
  simp only [hh,e]
  rw [if_true]
  congr 1
  omega
private theorem s2_5 (v : Nat) : step (57982058496*v+201719841,6) = (86973087744*v+302579762,0) := by
  have e : (57982058496*v+201719841)%2 = 1 := by omega
  have hh : H 6 = 1 := by decide
  unfold step
  simp only [hh,e]
  rw [if_true]
  congr 1
  omega
private theorem s2_6 (v : Nat) : step (86973087744*v+302579762,0) = (130459631616*v+453869643,1) := by
  have e : (86973087744*v+302579762)%2 = 0 := by omega
  have hh : H 0 = 0 := by decide
  unfold step
  simp only [hh,e]
  rw [if_true]
  congr 1
  omega
private theorem s2_7 (v : Nat) : step (130459631616*v+453869643,1) = (65229815808*v+226934822,2) := by
  have e : (130459631616*v+453869643)%2 = 1 := by omega
  have hh : H 1 = 0 := by decide
  unfold step
  simp only [hh,e]
  rw [if_neg (by decide : ¬ (1 = 0))]
  congr 1
  omega
private theorem s2_8 (v : Nat) : step (65229815808*v+226934822,2) = (97844723712*v+340402233,3) := by
  have e : (65229815808*v+226934822)%2 = 0 := by omega
  have hh : H 2 = 0 := by decide
  unfold step
  simp only [hh,e]
  rw [if_true]
  congr 1
  omega
private theorem s2_9 (v : Nat) : step (97844723712*v+340402233,3) = (146767085568*v+510603350,4) := by
  have e : (97844723712*v+340402233)%2 = 1 := by omega
  have hh : H 3 = 1 := by decide
  unfold step
  simp only [hh,e]
  rw [if_true]
  congr 1
  omega
private theorem s2_10 (v : Nat) : step (146767085568*v+510603350,4) = (220150628352*v+765905025,5) := by
  have e : (146767085568*v+510603350)%2 = 0 := by omega
  have hh : H 4 = 0 := by decide
  unfold step
  simp only [hh,e]
  rw [if_true]
  congr 1
  omega
private theorem s2_11 (v : Nat) : step (220150628352*v+765905025,5) = (110075314176*v+382952513,6) := by
  have e : (220150628352*v+765905025)%2 = 1 := by omega
  have hh : H 5 = 0 := by decide
  unfold step
  simp only [hh,e]
  rw [if_neg (by decide : ¬ (1 = 0))]
  congr 1
  omega
private theorem s2_12 (v : Nat) : step (110075314176*v+382952513,6) = (165112971264*v+574428770,0) := by
  have e : (110075314176*v+382952513)%2 = 1 := by omega
  have hh : H 6 = 1 := by decide
  unfold step
  simp only [hh,e]
  rw [if_true]
  congr 1
  omega
private theorem s2_13 (v : Nat) : step (165112971264*v+574428770,0) = (247669456896*v+861643155,1) := by
  have e : (165112971264*v+574428770)%2 = 0 := by omega
  have hh : H 0 = 0 := by decide
  unfold step
  simp only [hh,e]
  rw [if_true]
  congr 1
  omega
private theorem s2_14 (v : Nat) : step (247669456896*v+861643155,1) = (123834728448*v+430821578,2) := by
  have e : (247669456896*v+861643155)%2 = 1 := by omega
  have hh : H 1 = 0 := by decide
  unfold step
  simp only [hh,e]
  rw [if_neg (by decide : ¬ (1 = 0))]
  congr 1
  omega
private theorem s2_15 (v : Nat) : step (123834728448*v+430821578,2) = (185752092672*v+646232367,3) := by
  have e : (123834728448*v+430821578)%2 = 0 := by omega
  have hh : H 2 = 0 := by decide
  unfold step
  simp only [hh,e]
  rw [if_true]
  congr 1
  omega
private theorem s2_16 (v : Nat) : step (185752092672*v+646232367,3) = (278628139008*v+969348551,4) := by
  have e : (185752092672*v+646232367)%2 = 1 := by omega
  have hh : H 3 = 1 := by decide
  unfold step
  simp only [hh,e]
  rw [if_true]
  congr 1
  omega
private theorem s2_17 (v : Nat) : step (278628139008*v+969348551,4) = (139314069504*v+484674276,5) := by
  have e : (278628139008*v+969348551)%2 = 1 := by omega
  have hh : H 4 = 0 := by decide
  unfold step
  simp only [hh,e]
  rw [if_neg (by decide : ¬ (1 = 0))]
  congr 1
  omega
private theorem s2_18 (v : Nat) : step (139314069504*v+484674276,5) = (208971104256*v+727011414,6) := by
  have e : (139314069504*v+484674276)%2 = 0 := by omega
  have hh : H 5 = 0 := by decide
  unfold step
  simp only [hh,e]
  rw [if_true]
  congr 1
  omega
private theorem s2_19 (v : Nat) : step (208971104256*v+727011414,6) = (104485552128*v+363505707,0) := by
  have e : (208971104256*v+727011414)%2 = 0 := by omega
  have hh : H 6 = 1 := by decide
  unfold step
  simp only [hh,e]
  rw [if_neg (by decide : ¬ (0 = 1))]
  congr 1
  omega
private theorem s2_20 (v : Nat) : step (104485552128*v+363505707,0) = (52242776064*v+181752854,1) := by
  have e : (104485552128*v+363505707)%2 = 1 := by omega
  have hh : H 0 = 0 := by decide
  unfold step
  simp only [hh,e]
  rw [if_neg (by decide : ¬ (1 = 0))]
  congr 1
  omega
private theorem s2_21 (v : Nat) : step (52242776064*v+181752854,1) = (78364164096*v+272629281,2) := by
  have e : (52242776064*v+181752854)%2 = 0 := by omega
  have hh : H 1 = 0 := by decide
  unfold step
  simp only [hh,e]
  rw [if_true]
  congr 1
  omega
private theorem s2_22 (v : Nat) : step (78364164096*v+272629281,2) = (39182082048*v+136314641,3) := by
  have e : (78364164096*v+272629281)%2 = 1 := by omega
  have hh : H 2 = 0 := by decide
  unfold step
  simp only [hh,e]
  rw [if_neg (by decide : ¬ (1 = 0))]
  congr 1
  omega
private theorem s2_23 (v : Nat) : step (39182082048*v+136314641,3) = (58773123072*v+204471962,4) := by
  have e : (39182082048*v+136314641)%2 = 1 := by omega
  have hh : H 3 = 1 := by decide
  unfold step
  simp only [hh,e]
  rw [if_true]
  congr 1
  omega
private theorem s2_24 (v : Nat) : step (58773123072*v+204471962,4) = (88159684608*v+306707943,5) := by
  have e : (58773123072*v+204471962)%2 = 0 := by omega
  have hh : H 4 = 0 := by decide
  unfold step
  simp only [hh,e]
  rw [if_true]
  congr 1
  omega
private theorem s2_25 (v : Nat) : step (88159684608*v+306707943,5) = (44079842304*v+153353972,6) := by
  have e : (88159684608*v+306707943)%2 = 1 := by omega
  have hh : H 5 = 0 := by decide
  unfold step
  simp only [hh,e]
  rw [if_neg (by decide : ¬ (1 = 0))]
  congr 1
  omega
private theorem s2_26 (v : Nat) : step (44079842304*v+153353972,6) = (22039921152*v+76676986,0) := by
  have e : (44079842304*v+153353972)%2 = 0 := by omega
  have hh : H 6 = 1 := by decide
  unfold step
  simp only [hh,e]
  rw [if_neg (by decide : ¬ (0 = 1))]
  congr 1
  omega
private theorem s2_27 (v : Nat) : step (22039921152*v+76676986,0) = (33059881728*v+115015479,1) := by
  have e : (22039921152*v+76676986)%2 = 0 := by omega
  have hh : H 0 = 0 := by decide
  unfold step
  simp only [hh,e]
  rw [if_true]
  congr 1
  omega
private theorem s2_28 (v : Nat) : step (33059881728*v+115015479,1) = (16529940864*v+57507740,2) := by
  have e : (33059881728*v+115015479)%2 = 1 := by omega
  have hh : H 1 = 0 := by decide
  unfold step
  simp only [hh,e]
  rw [if_neg (by decide : ¬ (1 = 0))]
  congr 1
  omega
private theorem s2_29 (v : Nat) : step (16529940864*v+57507740,2) = (24794911296*v+86261610,3) := by
  have e : (16529940864*v+57507740)%2 = 0 := by omega
  have hh : H 2 = 0 := by decide
  unfold step
  simp only [hh,e]
  rw [if_true]
  congr 1
  omega
private theorem s2_30 (v : Nat) : step (24794911296*v+86261610,3) = (12397455648*v+43130805,4) := by
  have e : (24794911296*v+86261610)%2 = 0 := by omega
  have hh : H 3 = 1 := by decide
  unfold step
  simp only [hh,e]
  rw [if_neg (by decide : ¬ (0 = 1))]
  congr 1
  omega
private theorem s2_31 (v : Nat) : step (12397455648*v+43130805,4) = (6198727824*v+21565403,5) := by
  have e : (12397455648*v+43130805)%2 = 1 := by omega
  have hh : H 4 = 0 := by decide
  unfold step
  simp only [hh,e]
  rw [if_neg (by decide : ¬ (1 = 0))]
  congr 1
  omega
private theorem s2_32 (v : Nat) : step (6198727824*v+21565403,5) = (3099363912*v+10782702,6) := by
  have e : (6198727824*v+21565403)%2 = 1 := by omega
  have hh : H 5 = 0 := by decide
  unfold step
  simp only [hh,e]
  rw [if_neg (by decide : ¬ (1 = 0))]
  congr 1
  omega
theorem part2_32 (v : Nat) : run 1 (6198727824*v+21565403,5) = (3099363912*v+10782702,6) := by
  exact (run.eq_2 (6198727824*v+21565403,5) 0).trans ((congrArg (run 0) (s2_32 v)).trans (run.eq_1 _))
theorem part2_31 (v : Nat) : run 2 (12397455648*v+43130805,4) = (3099363912*v+10782702,6) := by
  exact (run.eq_2 (12397455648*v+43130805,4) 1).trans ((congrArg (run 1) (s2_31 v)).trans (part2_32 v))
theorem part2_30 (v : Nat) : run 3 (24794911296*v+86261610,3) = (3099363912*v+10782702,6) := by
  exact (run.eq_2 (24794911296*v+86261610,3) 2).trans ((congrArg (run 2) (s2_30 v)).trans (part2_31 v))
theorem part2_29 (v : Nat) : run 4 (16529940864*v+57507740,2) = (3099363912*v+10782702,6) := by
  exact (run.eq_2 (16529940864*v+57507740,2) 3).trans ((congrArg (run 3) (s2_29 v)).trans (part2_30 v))
theorem part2_28 (v : Nat) : run 5 (33059881728*v+115015479,1) = (3099363912*v+10782702,6) := by
  exact (run.eq_2 (33059881728*v+115015479,1) 4).trans ((congrArg (run 4) (s2_28 v)).trans (part2_29 v))
theorem part2_27 (v : Nat) : run 6 (22039921152*v+76676986,0) = (3099363912*v+10782702,6) := by
  exact (run.eq_2 (22039921152*v+76676986,0) 5).trans ((congrArg (run 5) (s2_27 v)).trans (part2_28 v))
theorem part2_26 (v : Nat) : run 7 (44079842304*v+153353972,6) = (3099363912*v+10782702,6) := by
  exact (run.eq_2 (44079842304*v+153353972,6) 6).trans ((congrArg (run 6) (s2_26 v)).trans (part2_27 v))
theorem part2_25 (v : Nat) : run 8 (88159684608*v+306707943,5) = (3099363912*v+10782702,6) := by
  exact (run.eq_2 (88159684608*v+306707943,5) 7).trans ((congrArg (run 7) (s2_25 v)).trans (part2_26 v))
theorem part2_24 (v : Nat) : run 9 (58773123072*v+204471962,4) = (3099363912*v+10782702,6) := by
  exact (run.eq_2 (58773123072*v+204471962,4) 8).trans ((congrArg (run 8) (s2_24 v)).trans (part2_25 v))
theorem part2_23 (v : Nat) : run 10 (39182082048*v+136314641,3) = (3099363912*v+10782702,6) := by
  exact (run.eq_2 (39182082048*v+136314641,3) 9).trans ((congrArg (run 9) (s2_23 v)).trans (part2_24 v))
theorem part2_22 (v : Nat) : run 11 (78364164096*v+272629281,2) = (3099363912*v+10782702,6) := by
  exact (run.eq_2 (78364164096*v+272629281,2) 10).trans ((congrArg (run 10) (s2_22 v)).trans (part2_23 v))
theorem part2_21 (v : Nat) : run 12 (52242776064*v+181752854,1) = (3099363912*v+10782702,6) := by
  exact (run.eq_2 (52242776064*v+181752854,1) 11).trans ((congrArg (run 11) (s2_21 v)).trans (part2_22 v))
theorem part2_20 (v : Nat) : run 13 (104485552128*v+363505707,0) = (3099363912*v+10782702,6) := by
  exact (run.eq_2 (104485552128*v+363505707,0) 12).trans ((congrArg (run 12) (s2_20 v)).trans (part2_21 v))
theorem part2_19 (v : Nat) : run 14 (208971104256*v+727011414,6) = (3099363912*v+10782702,6) := by
  exact (run.eq_2 (208971104256*v+727011414,6) 13).trans ((congrArg (run 13) (s2_19 v)).trans (part2_20 v))
theorem part2_18 (v : Nat) : run 15 (139314069504*v+484674276,5) = (3099363912*v+10782702,6) := by
  exact (run.eq_2 (139314069504*v+484674276,5) 14).trans ((congrArg (run 14) (s2_18 v)).trans (part2_19 v))
theorem part2_17 (v : Nat) : run 16 (278628139008*v+969348551,4) = (3099363912*v+10782702,6) := by
  exact (run.eq_2 (278628139008*v+969348551,4) 15).trans ((congrArg (run 15) (s2_17 v)).trans (part2_18 v))
theorem part2_16 (v : Nat) : run 17 (185752092672*v+646232367,3) = (3099363912*v+10782702,6) := by
  exact (run.eq_2 (185752092672*v+646232367,3) 16).trans ((congrArg (run 16) (s2_16 v)).trans (part2_17 v))
theorem part2_15 (v : Nat) : run 18 (123834728448*v+430821578,2) = (3099363912*v+10782702,6) := by
  exact (run.eq_2 (123834728448*v+430821578,2) 17).trans ((congrArg (run 17) (s2_15 v)).trans (part2_16 v))
theorem part2_14 (v : Nat) : run 19 (247669456896*v+861643155,1) = (3099363912*v+10782702,6) := by
  exact (run.eq_2 (247669456896*v+861643155,1) 18).trans ((congrArg (run 18) (s2_14 v)).trans (part2_15 v))
theorem part2_13 (v : Nat) : run 20 (165112971264*v+574428770,0) = (3099363912*v+10782702,6) := by
  exact (run.eq_2 (165112971264*v+574428770,0) 19).trans ((congrArg (run 19) (s2_13 v)).trans (part2_14 v))
theorem part2_12 (v : Nat) : run 21 (110075314176*v+382952513,6) = (3099363912*v+10782702,6) := by
  exact (run.eq_2 (110075314176*v+382952513,6) 20).trans ((congrArg (run 20) (s2_12 v)).trans (part2_13 v))
theorem part2_11 (v : Nat) : run 22 (220150628352*v+765905025,5) = (3099363912*v+10782702,6) := by
  exact (run.eq_2 (220150628352*v+765905025,5) 21).trans ((congrArg (run 21) (s2_11 v)).trans (part2_12 v))
theorem part2_10 (v : Nat) : run 23 (146767085568*v+510603350,4) = (3099363912*v+10782702,6) := by
  exact (run.eq_2 (146767085568*v+510603350,4) 22).trans ((congrArg (run 22) (s2_10 v)).trans (part2_11 v))
theorem part2_9 (v : Nat) : run 24 (97844723712*v+340402233,3) = (3099363912*v+10782702,6) := by
  exact (run.eq_2 (97844723712*v+340402233,3) 23).trans ((congrArg (run 23) (s2_9 v)).trans (part2_10 v))
theorem part2_8 (v : Nat) : run 25 (65229815808*v+226934822,2) = (3099363912*v+10782702,6) := by
  exact (run.eq_2 (65229815808*v+226934822,2) 24).trans ((congrArg (run 24) (s2_8 v)).trans (part2_9 v))
theorem part2_7 (v : Nat) : run 26 (130459631616*v+453869643,1) = (3099363912*v+10782702,6) := by
  exact (run.eq_2 (130459631616*v+453869643,1) 25).trans ((congrArg (run 25) (s2_7 v)).trans (part2_8 v))
theorem part2_6 (v : Nat) : run 27 (86973087744*v+302579762,0) = (3099363912*v+10782702,6) := by
  exact (run.eq_2 (86973087744*v+302579762,0) 26).trans ((congrArg (run 26) (s2_6 v)).trans (part2_7 v))
theorem part2_5 (v : Nat) : run 28 (57982058496*v+201719841,6) = (3099363912*v+10782702,6) := by
  exact (run.eq_2 (57982058496*v+201719841,6) 27).trans ((congrArg (run 27) (s2_5 v)).trans (part2_6 v))
theorem part2_4 (v : Nat) : run 29 (38654705664*v+134479894,5) = (3099363912*v+10782702,6) := by
  exact (run.eq_2 (38654705664*v+134479894,5) 28).trans ((congrArg (run 28) (s2_4 v)).trans (part2_5 v))
theorem part2_3 (v : Nat) : run 30 (77309411328*v+268959787,4) = (3099363912*v+10782702,6) := by
  exact (run.eq_2 (77309411328*v+268959787,4) 29).trans ((congrArg (run 29) (s2_3 v)).trans (part2_4 v))
theorem part2_2 (v : Nat) : run 31 (154618822656*v+537919574,3) = (3099363912*v+10782702,6) := by
  exact (run.eq_2 (154618822656*v+537919574,3) 30).trans ((congrArg (run 30) (s2_2 v)).trans (part2_3 v))
theorem part2_1 (v : Nat) : run 32 (309237645312*v+1075839147,2) = (3099363912*v+10782702,6) := by
  exact (run.eq_2 (309237645312*v+1075839147,2) 31).trans ((congrArg (run 31) (s2_1 v)).trans (part2_2 v))
theorem r2 (v : Nat) : run 33 (206158430208*v+717226098,1) = (3099363912*v+10782702,6) := by
  exact (run.eq_2 (206158430208*v+717226098,1) 32).trans ((congrArg (run 32) (s2_0 v)).trans (part2_1 v))
private theorem s3_0 (v : Nat) : step (27518828544*v+95738124,1) = (41278242816*v+143607186,2) := by
  have e : (27518828544*v+95738124)%2 = 0 := by omega
  have hh : H 1 = 0 := by decide
  unfold step
  simp only [hh,e]
  rw [if_true]
  congr 1
  omega
private theorem s3_1 (v : Nat) : step (41278242816*v+143607186,2) = (61917364224*v+215410779,3) := by
  have e : (41278242816*v+143607186)%2 = 0 := by omega
  have hh : H 2 = 0 := by decide
  unfold step
  simp only [hh,e]
  rw [if_true]
  congr 1
  omega
private theorem s3_2 (v : Nat) : step (61917364224*v+215410779,3) = (92876046336*v+323116169,4) := by
  have e : (61917364224*v+215410779)%2 = 1 := by omega
  have hh : H 3 = 1 := by decide
  unfold step
  simp only [hh,e]
  rw [if_true]
  congr 1
  omega
private theorem s3_3 (v : Nat) : step (92876046336*v+323116169,4) = (46438023168*v+161558085,5) := by
  have e : (92876046336*v+323116169)%2 = 1 := by omega
  have hh : H 4 = 0 := by decide
  unfold step
  simp only [hh,e]
  rw [if_neg (by decide : ¬ (1 = 0))]
  congr 1
  omega
private theorem s3_4 (v : Nat) : step (46438023168*v+161558085,5) = (23219011584*v+80779043,6) := by
  have e : (46438023168*v+161558085)%2 = 1 := by omega
  have hh : H 5 = 0 := by decide
  unfold step
  simp only [hh,e]
  rw [if_neg (by decide : ¬ (1 = 0))]
  congr 1
  omega
private theorem s3_5 (v : Nat) : step (23219011584*v+80779043,6) = (34828517376*v+121168565,0) := by
  have e : (23219011584*v+80779043)%2 = 1 := by omega
  have hh : H 6 = 1 := by decide
  unfold step
  simp only [hh,e]
  rw [if_true]
  congr 1
  omega
private theorem s3_6 (v : Nat) : step (34828517376*v+121168565,0) = (17414258688*v+60584283,1) := by
  have e : (34828517376*v+121168565)%2 = 1 := by omega
  have hh : H 0 = 0 := by decide
  unfold step
  simp only [hh,e]
  rw [if_neg (by decide : ¬ (1 = 0))]
  congr 1
  omega
private theorem s3_7 (v : Nat) : step (17414258688*v+60584283,1) = (8707129344*v+30292142,2) := by
  have e : (17414258688*v+60584283)%2 = 1 := by omega
  have hh : H 1 = 0 := by decide
  unfold step
  simp only [hh,e]
  rw [if_neg (by decide : ¬ (1 = 0))]
  congr 1
  omega
private theorem s3_8 (v : Nat) : step (8707129344*v+30292142,2) = (13060694016*v+45438213,3) := by
  have e : (8707129344*v+30292142)%2 = 0 := by omega
  have hh : H 2 = 0 := by decide
  unfold step
  simp only [hh,e]
  rw [if_true]
  congr 1
  omega
private theorem s3_9 (v : Nat) : step (13060694016*v+45438213,3) = (19591041024*v+68157320,4) := by
  have e : (13060694016*v+45438213)%2 = 1 := by omega
  have hh : H 3 = 1 := by decide
  unfold step
  simp only [hh,e]
  rw [if_true]
  congr 1
  omega
private theorem s3_10 (v : Nat) : step (19591041024*v+68157320,4) = (29386561536*v+102235980,5) := by
  have e : (19591041024*v+68157320)%2 = 0 := by omega
  have hh : H 4 = 0 := by decide
  unfold step
  simp only [hh,e]
  rw [if_true]
  congr 1
  omega
private theorem s3_11 (v : Nat) : step (29386561536*v+102235980,5) = (44079842304*v+153353970,6) := by
  have e : (29386561536*v+102235980)%2 = 0 := by omega
  have hh : H 5 = 0 := by decide
  unfold step
  simp only [hh,e]
  rw [if_true]
  congr 1
  omega
private theorem s3_12 (v : Nat) : step (44079842304*v+153353970,6) = (22039921152*v+76676985,0) := by
  have e : (44079842304*v+153353970)%2 = 0 := by omega
  have hh : H 6 = 1 := by decide
  unfold step
  simp only [hh,e]
  rw [if_neg (by decide : ¬ (0 = 1))]
  congr 1
  omega
private theorem s3_13 (v : Nat) : step (22039921152*v+76676985,0) = (11019960576*v+38338493,1) := by
  have e : (22039921152*v+76676985)%2 = 1 := by omega
  have hh : H 0 = 0 := by decide
  unfold step
  simp only [hh,e]
  rw [if_neg (by decide : ¬ (1 = 0))]
  congr 1
  omega
private theorem s3_14 (v : Nat) : step (11019960576*v+38338493,1) = (5509980288*v+19169247,2) := by
  have e : (11019960576*v+38338493)%2 = 1 := by omega
  have hh : H 1 = 0 := by decide
  unfold step
  simp only [hh,e]
  rw [if_neg (by decide : ¬ (1 = 0))]
  congr 1
  omega
private theorem s3_15 (v : Nat) : step (5509980288*v+19169247,2) = (2754990144*v+9584624,3) := by
  have e : (5509980288*v+19169247)%2 = 1 := by omega
  have hh : H 2 = 0 := by decide
  unfold step
  simp only [hh,e]
  rw [if_neg (by decide : ¬ (1 = 0))]
  congr 1
  omega
private theorem s3_16 (v : Nat) : step (2754990144*v+9584624,3) = (1377495072*v+4792312,4) := by
  have e : (2754990144*v+9584624)%2 = 0 := by omega
  have hh : H 3 = 1 := by decide
  unfold step
  simp only [hh,e]
  rw [if_neg (by decide : ¬ (0 = 1))]
  congr 1
  omega
private theorem s3_17 (v : Nat) : step (1377495072*v+4792312,4) = (2066242608*v+7188468,5) := by
  have e : (1377495072*v+4792312)%2 = 0 := by omega
  have hh : H 4 = 0 := by decide
  unfold step
  simp only [hh,e]
  rw [if_true]
  congr 1
  omega
private theorem s3_18 (v : Nat) : step (2066242608*v+7188468,5) = (3099363912*v+10782702,6) := by
  have e : (2066242608*v+7188468)%2 = 0 := by omega
  have hh : H 5 = 0 := by decide
  unfold step
  simp only [hh,e]
  rw [if_true]
  congr 1
  omega
theorem part3_18 (v : Nat) : run 1 (2066242608*v+7188468,5) = (3099363912*v+10782702,6) := by
  exact (run.eq_2 (2066242608*v+7188468,5) 0).trans ((congrArg (run 0) (s3_18 v)).trans (run.eq_1 _))
theorem part3_17 (v : Nat) : run 2 (1377495072*v+4792312,4) = (3099363912*v+10782702,6) := by
  exact (run.eq_2 (1377495072*v+4792312,4) 1).trans ((congrArg (run 1) (s3_17 v)).trans (part3_18 v))
theorem part3_16 (v : Nat) : run 3 (2754990144*v+9584624,3) = (3099363912*v+10782702,6) := by
  exact (run.eq_2 (2754990144*v+9584624,3) 2).trans ((congrArg (run 2) (s3_16 v)).trans (part3_17 v))
theorem part3_15 (v : Nat) : run 4 (5509980288*v+19169247,2) = (3099363912*v+10782702,6) := by
  exact (run.eq_2 (5509980288*v+19169247,2) 3).trans ((congrArg (run 3) (s3_15 v)).trans (part3_16 v))
theorem part3_14 (v : Nat) : run 5 (11019960576*v+38338493,1) = (3099363912*v+10782702,6) := by
  exact (run.eq_2 (11019960576*v+38338493,1) 4).trans ((congrArg (run 4) (s3_14 v)).trans (part3_15 v))
theorem part3_13 (v : Nat) : run 6 (22039921152*v+76676985,0) = (3099363912*v+10782702,6) := by
  exact (run.eq_2 (22039921152*v+76676985,0) 5).trans ((congrArg (run 5) (s3_13 v)).trans (part3_14 v))
theorem part3_12 (v : Nat) : run 7 (44079842304*v+153353970,6) = (3099363912*v+10782702,6) := by
  exact (run.eq_2 (44079842304*v+153353970,6) 6).trans ((congrArg (run 6) (s3_12 v)).trans (part3_13 v))
theorem part3_11 (v : Nat) : run 8 (29386561536*v+102235980,5) = (3099363912*v+10782702,6) := by
  exact (run.eq_2 (29386561536*v+102235980,5) 7).trans ((congrArg (run 7) (s3_11 v)).trans (part3_12 v))
theorem part3_10 (v : Nat) : run 9 (19591041024*v+68157320,4) = (3099363912*v+10782702,6) := by
  exact (run.eq_2 (19591041024*v+68157320,4) 8).trans ((congrArg (run 8) (s3_10 v)).trans (part3_11 v))
theorem part3_9 (v : Nat) : run 10 (13060694016*v+45438213,3) = (3099363912*v+10782702,6) := by
  exact (run.eq_2 (13060694016*v+45438213,3) 9).trans ((congrArg (run 9) (s3_9 v)).trans (part3_10 v))
theorem part3_8 (v : Nat) : run 11 (8707129344*v+30292142,2) = (3099363912*v+10782702,6) := by
  exact (run.eq_2 (8707129344*v+30292142,2) 10).trans ((congrArg (run 10) (s3_8 v)).trans (part3_9 v))
theorem part3_7 (v : Nat) : run 12 (17414258688*v+60584283,1) = (3099363912*v+10782702,6) := by
  exact (run.eq_2 (17414258688*v+60584283,1) 11).trans ((congrArg (run 11) (s3_7 v)).trans (part3_8 v))
theorem part3_6 (v : Nat) : run 13 (34828517376*v+121168565,0) = (3099363912*v+10782702,6) := by
  exact (run.eq_2 (34828517376*v+121168565,0) 12).trans ((congrArg (run 12) (s3_6 v)).trans (part3_7 v))
theorem part3_5 (v : Nat) : run 14 (23219011584*v+80779043,6) = (3099363912*v+10782702,6) := by
  exact (run.eq_2 (23219011584*v+80779043,6) 13).trans ((congrArg (run 13) (s3_5 v)).trans (part3_6 v))
theorem part3_4 (v : Nat) : run 15 (46438023168*v+161558085,5) = (3099363912*v+10782702,6) := by
  exact (run.eq_2 (46438023168*v+161558085,5) 14).trans ((congrArg (run 14) (s3_4 v)).trans (part3_5 v))
theorem part3_3 (v : Nat) : run 16 (92876046336*v+323116169,4) = (3099363912*v+10782702,6) := by
  exact (run.eq_2 (92876046336*v+323116169,4) 15).trans ((congrArg (run 15) (s3_3 v)).trans (part3_4 v))
theorem part3_2 (v : Nat) : run 17 (61917364224*v+215410779,3) = (3099363912*v+10782702,6) := by
  exact (run.eq_2 (61917364224*v+215410779,3) 16).trans ((congrArg (run 16) (s3_2 v)).trans (part3_3 v))
theorem part3_1 (v : Nat) : run 18 (41278242816*v+143607186,2) = (3099363912*v+10782702,6) := by
  exact (run.eq_2 (41278242816*v+143607186,2) 17).trans ((congrArg (run 17) (s3_1 v)).trans (part3_2 v))
theorem r3 (v : Nat) : run 19 (27518828544*v+95738124,1) = (3099363912*v+10782702,6) := by
  exact (run.eq_2 (27518828544*v+95738124,1) 18).trans ((congrArg (run 18) (s3_0 v)).trans (part3_1 v))
private theorem s4_0 (v : Nat) : step (27518828544*v+95738124,1) = (41278242816*v+143607186,2) := by
  have e : (27518828544*v+95738124)%2 = 0 := by omega
  have hh : H 1 = 0 := by decide
  unfold step
  simp only [hh,e]
  rw [if_true]
  congr 1
  omega
private theorem s4_1 (v : Nat) : step (41278242816*v+143607186,2) = (61917364224*v+215410779,3) := by
  have e : (41278242816*v+143607186)%2 = 0 := by omega
  have hh : H 2 = 0 := by decide
  unfold step
  simp only [hh,e]
  rw [if_true]
  congr 1
  omega
private theorem s4_2 (v : Nat) : step (61917364224*v+215410779,3) = (92876046336*v+323116169,4) := by
  have e : (61917364224*v+215410779)%2 = 1 := by omega
  have hh : H 3 = 1 := by decide
  unfold step
  simp only [hh,e]
  rw [if_true]
  congr 1
  omega
private theorem s4_3 (v : Nat) : step (92876046336*v+323116169,4) = (46438023168*v+161558085,5) := by
  have e : (92876046336*v+323116169)%2 = 1 := by omega
  have hh : H 4 = 0 := by decide
  unfold step
  simp only [hh,e]
  rw [if_neg (by decide : ¬ (1 = 0))]
  congr 1
  omega
private theorem s4_4 (v : Nat) : step (46438023168*v+161558085,5) = (23219011584*v+80779043,6) := by
  have e : (46438023168*v+161558085)%2 = 1 := by omega
  have hh : H 5 = 0 := by decide
  unfold step
  simp only [hh,e]
  rw [if_neg (by decide : ¬ (1 = 0))]
  congr 1
  omega
private theorem s4_5 (v : Nat) : step (23219011584*v+80779043,6) = (34828517376*v+121168565,0) := by
  have e : (23219011584*v+80779043)%2 = 1 := by omega
  have hh : H 6 = 1 := by decide
  unfold step
  simp only [hh,e]
  rw [if_true]
  congr 1
  omega
private theorem s4_6 (v : Nat) : step (34828517376*v+121168565,0) = (17414258688*v+60584283,1) := by
  have e : (34828517376*v+121168565)%2 = 1 := by omega
  have hh : H 0 = 0 := by decide
  unfold step
  simp only [hh,e]
  rw [if_neg (by decide : ¬ (1 = 0))]
  congr 1
  omega
private theorem s4_7 (v : Nat) : step (17414258688*v+60584283,1) = (8707129344*v+30292142,2) := by
  have e : (17414258688*v+60584283)%2 = 1 := by omega
  have hh : H 1 = 0 := by decide
  unfold step
  simp only [hh,e]
  rw [if_neg (by decide : ¬ (1 = 0))]
  congr 1
  omega
private theorem s4_8 (v : Nat) : step (8707129344*v+30292142,2) = (13060694016*v+45438213,3) := by
  have e : (8707129344*v+30292142)%2 = 0 := by omega
  have hh : H 2 = 0 := by decide
  unfold step
  simp only [hh,e]
  rw [if_true]
  congr 1
  omega
private theorem s4_9 (v : Nat) : step (13060694016*v+45438213,3) = (19591041024*v+68157320,4) := by
  have e : (13060694016*v+45438213)%2 = 1 := by omega
  have hh : H 3 = 1 := by decide
  unfold step
  simp only [hh,e]
  rw [if_true]
  congr 1
  omega
private theorem s4_10 (v : Nat) : step (19591041024*v+68157320,4) = (29386561536*v+102235980,5) := by
  have e : (19591041024*v+68157320)%2 = 0 := by omega
  have hh : H 4 = 0 := by decide
  unfold step
  simp only [hh,e]
  rw [if_true]
  congr 1
  omega
private theorem s4_11 (v : Nat) : step (29386561536*v+102235980,5) = (44079842304*v+153353970,6) := by
  have e : (29386561536*v+102235980)%2 = 0 := by omega
  have hh : H 5 = 0 := by decide
  unfold step
  simp only [hh,e]
  rw [if_true]
  congr 1
  omega
private theorem s4_12 (v : Nat) : step (44079842304*v+153353970,6) = (22039921152*v+76676985,0) := by
  have e : (44079842304*v+153353970)%2 = 0 := by omega
  have hh : H 6 = 1 := by decide
  unfold step
  simp only [hh,e]
  rw [if_neg (by decide : ¬ (0 = 1))]
  congr 1
  omega
private theorem s4_13 (v : Nat) : step (22039921152*v+76676985,0) = (11019960576*v+38338493,1) := by
  have e : (22039921152*v+76676985)%2 = 1 := by omega
  have hh : H 0 = 0 := by decide
  unfold step
  simp only [hh,e]
  rw [if_neg (by decide : ¬ (1 = 0))]
  congr 1
  omega
private theorem s4_14 (v : Nat) : step (11019960576*v+38338493,1) = (5509980288*v+19169247,2) := by
  have e : (11019960576*v+38338493)%2 = 1 := by omega
  have hh : H 1 = 0 := by decide
  unfold step
  simp only [hh,e]
  rw [if_neg (by decide : ¬ (1 = 0))]
  congr 1
  omega
private theorem s4_15 (v : Nat) : step (5509980288*v+19169247,2) = (2754990144*v+9584624,3) := by
  have e : (5509980288*v+19169247)%2 = 1 := by omega
  have hh : H 2 = 0 := by decide
  unfold step
  simp only [hh,e]
  rw [if_neg (by decide : ¬ (1 = 0))]
  congr 1
  omega
private theorem s4_16 (v : Nat) : step (2754990144*v+9584624,3) = (1377495072*v+4792312,4) := by
  have e : (2754990144*v+9584624)%2 = 0 := by omega
  have hh : H 3 = 1 := by decide
  unfold step
  simp only [hh,e]
  rw [if_neg (by decide : ¬ (0 = 1))]
  congr 1
  omega
private theorem s4_17 (v : Nat) : step (1377495072*v+4792312,4) = (2066242608*v+7188468,5) := by
  have e : (1377495072*v+4792312)%2 = 0 := by omega
  have hh : H 4 = 0 := by decide
  unfold step
  simp only [hh,e]
  rw [if_true]
  congr 1
  omega
private theorem s4_18 (v : Nat) : step (2066242608*v+7188468,5) = (3099363912*v+10782702,6) := by
  have e : (2066242608*v+7188468)%2 = 0 := by omega
  have hh : H 5 = 0 := by decide
  unfold step
  simp only [hh,e]
  rw [if_true]
  congr 1
  omega
private theorem s4_19 (v : Nat) : step (3099363912*v+10782702,6) = (1549681956*v+5391351,0) := by
  have e : (3099363912*v+10782702)%2 = 0 := by omega
  have hh : H 6 = 1 := by decide
  unfold step
  simp only [hh,e]
  rw [if_neg (by decide : ¬ (0 = 1))]
  congr 1
  omega
private theorem s4_20 (v : Nat) : step (1549681956*v+5391351,0) = (774840978*v+2695676,1) := by
  have e : (1549681956*v+5391351)%2 = 1 := by omega
  have hh : H 0 = 0 := by decide
  unfold step
  simp only [hh,e]
  rw [if_neg (by decide : ¬ (1 = 0))]
  congr 1
  omega
private theorem s4_21 (v : Nat) : step (774840978*v+2695676,1) = (1162261467*v+4043514,2) := by
  have e : (774840978*v+2695676)%2 = 0 := by omega
  have hh : H 1 = 0 := by decide
  unfold step
  simp only [hh,e]
  rw [if_true]
  congr 1
  omega
theorem part4_21 (v : Nat) : run 1 (774840978*v+2695676,1) = (1162261467*v+4043514,2) := by
  exact (run.eq_2 (774840978*v+2695676,1) 0).trans ((congrArg (run 0) (s4_21 v)).trans (run.eq_1 _))
theorem part4_20 (v : Nat) : run 2 (1549681956*v+5391351,0) = (1162261467*v+4043514,2) := by
  exact (run.eq_2 (1549681956*v+5391351,0) 1).trans ((congrArg (run 1) (s4_20 v)).trans (part4_21 v))
theorem part4_19 (v : Nat) : run 3 (3099363912*v+10782702,6) = (1162261467*v+4043514,2) := by
  exact (run.eq_2 (3099363912*v+10782702,6) 2).trans ((congrArg (run 2) (s4_19 v)).trans (part4_20 v))
theorem part4_18 (v : Nat) : run 4 (2066242608*v+7188468,5) = (1162261467*v+4043514,2) := by
  exact (run.eq_2 (2066242608*v+7188468,5) 3).trans ((congrArg (run 3) (s4_18 v)).trans (part4_19 v))
theorem part4_17 (v : Nat) : run 5 (1377495072*v+4792312,4) = (1162261467*v+4043514,2) := by
  exact (run.eq_2 (1377495072*v+4792312,4) 4).trans ((congrArg (run 4) (s4_17 v)).trans (part4_18 v))
theorem part4_16 (v : Nat) : run 6 (2754990144*v+9584624,3) = (1162261467*v+4043514,2) := by
  exact (run.eq_2 (2754990144*v+9584624,3) 5).trans ((congrArg (run 5) (s4_16 v)).trans (part4_17 v))
theorem part4_15 (v : Nat) : run 7 (5509980288*v+19169247,2) = (1162261467*v+4043514,2) := by
  exact (run.eq_2 (5509980288*v+19169247,2) 6).trans ((congrArg (run 6) (s4_15 v)).trans (part4_16 v))
theorem part4_14 (v : Nat) : run 8 (11019960576*v+38338493,1) = (1162261467*v+4043514,2) := by
  exact (run.eq_2 (11019960576*v+38338493,1) 7).trans ((congrArg (run 7) (s4_14 v)).trans (part4_15 v))
theorem part4_13 (v : Nat) : run 9 (22039921152*v+76676985,0) = (1162261467*v+4043514,2) := by
  exact (run.eq_2 (22039921152*v+76676985,0) 8).trans ((congrArg (run 8) (s4_13 v)).trans (part4_14 v))
theorem part4_12 (v : Nat) : run 10 (44079842304*v+153353970,6) = (1162261467*v+4043514,2) := by
  exact (run.eq_2 (44079842304*v+153353970,6) 9).trans ((congrArg (run 9) (s4_12 v)).trans (part4_13 v))
theorem part4_11 (v : Nat) : run 11 (29386561536*v+102235980,5) = (1162261467*v+4043514,2) := by
  exact (run.eq_2 (29386561536*v+102235980,5) 10).trans ((congrArg (run 10) (s4_11 v)).trans (part4_12 v))
theorem part4_10 (v : Nat) : run 12 (19591041024*v+68157320,4) = (1162261467*v+4043514,2) := by
  exact (run.eq_2 (19591041024*v+68157320,4) 11).trans ((congrArg (run 11) (s4_10 v)).trans (part4_11 v))
theorem part4_9 (v : Nat) : run 13 (13060694016*v+45438213,3) = (1162261467*v+4043514,2) := by
  exact (run.eq_2 (13060694016*v+45438213,3) 12).trans ((congrArg (run 12) (s4_9 v)).trans (part4_10 v))
theorem part4_8 (v : Nat) : run 14 (8707129344*v+30292142,2) = (1162261467*v+4043514,2) := by
  exact (run.eq_2 (8707129344*v+30292142,2) 13).trans ((congrArg (run 13) (s4_8 v)).trans (part4_9 v))
theorem part4_7 (v : Nat) : run 15 (17414258688*v+60584283,1) = (1162261467*v+4043514,2) := by
  exact (run.eq_2 (17414258688*v+60584283,1) 14).trans ((congrArg (run 14) (s4_7 v)).trans (part4_8 v))
theorem part4_6 (v : Nat) : run 16 (34828517376*v+121168565,0) = (1162261467*v+4043514,2) := by
  exact (run.eq_2 (34828517376*v+121168565,0) 15).trans ((congrArg (run 15) (s4_6 v)).trans (part4_7 v))
theorem part4_5 (v : Nat) : run 17 (23219011584*v+80779043,6) = (1162261467*v+4043514,2) := by
  exact (run.eq_2 (23219011584*v+80779043,6) 16).trans ((congrArg (run 16) (s4_5 v)).trans (part4_6 v))
theorem part4_4 (v : Nat) : run 18 (46438023168*v+161558085,5) = (1162261467*v+4043514,2) := by
  exact (run.eq_2 (46438023168*v+161558085,5) 17).trans ((congrArg (run 17) (s4_4 v)).trans (part4_5 v))
theorem part4_3 (v : Nat) : run 19 (92876046336*v+323116169,4) = (1162261467*v+4043514,2) := by
  exact (run.eq_2 (92876046336*v+323116169,4) 18).trans ((congrArg (run 18) (s4_3 v)).trans (part4_4 v))
theorem part4_2 (v : Nat) : run 20 (61917364224*v+215410779,3) = (1162261467*v+4043514,2) := by
  exact (run.eq_2 (61917364224*v+215410779,3) 19).trans ((congrArg (run 19) (s4_2 v)).trans (part4_3 v))
theorem part4_1 (v : Nat) : run 21 (41278242816*v+143607186,2) = (1162261467*v+4043514,2) := by
  exact (run.eq_2 (41278242816*v+143607186,2) 20).trans ((congrArg (run 20) (s4_1 v)).trans (part4_2 v))
theorem r4 (v : Nat) : run 22 (27518828544*v+95738124,1) = (1162261467*v+4043514,2) := by
  exact (run.eq_2 (27518828544*v+95738124,1) 21).trans ((congrArg (run 21) (s4_0 v)).trans (part4_1 v))
private theorem s5_0 (v : Nat) : step (11019960576*v+38338494,1) = (16529940864*v+57507741,2) := by
  have e : (11019960576*v+38338494)%2 = 0 := by omega
  have hh : H 1 = 0 := by decide
  unfold step
  simp only [hh,e]
  rw [if_true]
  congr 1
  omega
private theorem s5_1 (v : Nat) : step (16529940864*v+57507741,2) = (8264970432*v+28753871,3) := by
  have e : (16529940864*v+57507741)%2 = 1 := by omega
  have hh : H 2 = 0 := by decide
  unfold step
  simp only [hh,e]
  rw [if_neg (by decide : ¬ (1 = 0))]
  congr 1
  omega
private theorem s5_2 (v : Nat) : step (8264970432*v+28753871,3) = (12397455648*v+43130807,4) := by
  have e : (8264970432*v+28753871)%2 = 1 := by omega
  have hh : H 3 = 1 := by decide
  unfold step
  simp only [hh,e]
  rw [if_true]
  congr 1
  omega
private theorem s5_3 (v : Nat) : step (12397455648*v+43130807,4) = (6198727824*v+21565404,5) := by
  have e : (12397455648*v+43130807)%2 = 1 := by omega
  have hh : H 4 = 0 := by decide
  unfold step
  simp only [hh,e]
  rw [if_neg (by decide : ¬ (1 = 0))]
  congr 1
  omega
private theorem s5_4 (v : Nat) : step (6198727824*v+21565404,5) = (9298091736*v+32348106,6) := by
  have e : (6198727824*v+21565404)%2 = 0 := by omega
  have hh : H 5 = 0 := by decide
  unfold step
  simp only [hh,e]
  rw [if_true]
  congr 1
  omega
private theorem s5_5 (v : Nat) : step (9298091736*v+32348106,6) = (4649045868*v+16174053,0) := by
  have e : (9298091736*v+32348106)%2 = 0 := by omega
  have hh : H 6 = 1 := by decide
  unfold step
  simp only [hh,e]
  rw [if_neg (by decide : ¬ (0 = 1))]
  congr 1
  omega
private theorem s5_6 (v : Nat) : step (4649045868*v+16174053,0) = (2324522934*v+8087027,1) := by
  have e : (4649045868*v+16174053)%2 = 1 := by omega
  have hh : H 0 = 0 := by decide
  unfold step
  simp only [hh,e]
  rw [if_neg (by decide : ¬ (1 = 0))]
  congr 1
  omega
private theorem s5_7 (v : Nat) : step (2324522934*v+8087027,1) = (1162261467*v+4043514,2) := by
  have e : (2324522934*v+8087027)%2 = 1 := by omega
  have hh : H 1 = 0 := by decide
  unfold step
  simp only [hh,e]
  rw [if_neg (by decide : ¬ (1 = 0))]
  congr 1
  omega
theorem part5_7 (v : Nat) : run 1 (2324522934*v+8087027,1) = (1162261467*v+4043514,2) := by
  exact (run.eq_2 (2324522934*v+8087027,1) 0).trans ((congrArg (run 0) (s5_7 v)).trans (run.eq_1 _))
theorem part5_6 (v : Nat) : run 2 (4649045868*v+16174053,0) = (1162261467*v+4043514,2) := by
  exact (run.eq_2 (4649045868*v+16174053,0) 1).trans ((congrArg (run 1) (s5_6 v)).trans (part5_7 v))
theorem part5_5 (v : Nat) : run 3 (9298091736*v+32348106,6) = (1162261467*v+4043514,2) := by
  exact (run.eq_2 (9298091736*v+32348106,6) 2).trans ((congrArg (run 2) (s5_5 v)).trans (part5_6 v))
theorem part5_4 (v : Nat) : run 4 (6198727824*v+21565404,5) = (1162261467*v+4043514,2) := by
  exact (run.eq_2 (6198727824*v+21565404,5) 3).trans ((congrArg (run 3) (s5_4 v)).trans (part5_5 v))
theorem part5_3 (v : Nat) : run 5 (12397455648*v+43130807,4) = (1162261467*v+4043514,2) := by
  exact (run.eq_2 (12397455648*v+43130807,4) 4).trans ((congrArg (run 4) (s5_3 v)).trans (part5_4 v))
theorem part5_2 (v : Nat) : run 6 (8264970432*v+28753871,3) = (1162261467*v+4043514,2) := by
  exact (run.eq_2 (8264970432*v+28753871,3) 5).trans ((congrArg (run 5) (s5_2 v)).trans (part5_3 v))
theorem part5_1 (v : Nat) : run 7 (16529940864*v+57507741,2) = (1162261467*v+4043514,2) := by
  exact (run.eq_2 (16529940864*v+57507741,2) 6).trans ((congrArg (run 6) (s5_1 v)).trans (part5_2 v))
theorem r5 (v : Nat) : run 8 (11019960576*v+38338494,1) = (1162261467*v+4043514,2) := by
  exact (run.eq_2 (11019960576*v+38338494,1) 7).trans ((congrArg (run 7) (s5_0 v)).trans (part5_1 v))
theorem descent1 (v : Nat) :
    0 < 15956354+4586471424*v ∧ 15956354+4586471424*v < 119537683+34359738368*v ∧
    run 33 (B (119537683+34359738368*v)) = run 19 (B (15956354+4586471424*v)) := by
  refine ⟨by omega, by omega, ?_⟩
  unfold B
  rw [show 6*(119537683+34359738368*v)=206158430208*v+717226098 by omega,
      show 6*(15956354+4586471424*v)=27518828544*v+95738124 by omega,r2,r3]
#print axioms descent1
theorem descent2 (v : Nat) :
    0 < 6389749+1836660096*v ∧ 6389749+1836660096*v < 15956354+4586471424*v ∧
    run 22 (B (15956354+4586471424*v)) = run 8 (B (6389749+1836660096*v)) := by
  refine ⟨by omega, by omega, ?_⟩
  unfold B
  rw [show 6*(15956354+4586471424*v)=27518828544*v+95738124 by omega,
      show 6*(6389749+1836660096*v)=11019960576*v+38338494 by omega,r4,r5]
#print axioms descent2

theorem twoStage (v : Nat) :
    let t := 119537683+34359738368*v
    let u := 15956354+4586471424*v
    let w := 6389749+1836660096*v
    t%128=19 ∧ 0<w ∧ w<u ∧ u<t ∧
      run 33 (B t) = run 19 (B u) ∧
      run 22 (B u) = run 8 (B w) ∧
      run 36 (B t) = run 8 (B w) := by
  dsimp
  have h := descent1 v
  have k := descent2 v
  refine ⟨by omega, k.1, k.2.1, h.2.1, h.2.2, k.2.2, ?_⟩
  exact (join 33 3 _).trans ((congrArg (run 3) h.2.2).trans ((join 19 3 _).symm.trans k.2.2))
#print axioms twoStage
end Repayment
