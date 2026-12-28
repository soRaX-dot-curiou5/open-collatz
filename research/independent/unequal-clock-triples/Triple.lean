import Std
namespace Triple
def T (n : Nat) : Nat := if n%2=0 then n/2 else (3*n+1)/2
def run : Nat → Nat → Nat
  | 0, x => x
  | n+1, x => T (run n x)
def A (v : Nat) := 2463+5308416*v
def B (v : Nat) := 2919+6291456*v
def C (v : Nat) := 3375+7274496*v
theorem predecessor (x y : Nat) (h : T x = y) (hy : y%3=0) :
    x=2*y ∧ x%3=0 := by
  unfold T at h
  split at h <;> omega
theorem ancestry (j x y : Nat) (h : run j x=y) (hy : y%3=0) :
    x=2^j*y := by
  induction j generalizing y with
  | zero => simpa [run] using h
  | succ j ih =>
    rw [run] at h
    have hp := predecessor _ _ h hy
    rw [ih _ rfl hp.2, hp.1, Nat.pow_succ]
    rw [Nat.mul_assoc]
attribute [irreducible] run
private theorem A0 (v : Nat) : run 0 (A v) = 5308416*v+2463 := by
  rw [run.eq_1]
  unfold A
  omega
private theorem As1 (v : Nat) : T (5308416*v+2463) = 7962624*v+3695 := by
  have e : (5308416*v+2463)%2=1 := by omega
  unfold T
  rw [e, if_neg (by decide : ¬ (1=0))]
  omega
private theorem A1 (v : Nat) : run 1 (A v) = 7962624*v+3695 := by
  exact (run.eq_2 (A v) 0).trans ((congrArg T (A0 v)).trans (As1 v))
private theorem As2 (v : Nat) : T (7962624*v+3695) = 11943936*v+5543 := by
  have e : (7962624*v+3695)%2=1 := by omega
  unfold T
  rw [e, if_neg (by decide : ¬ (1=0))]
  omega
private theorem A2 (v : Nat) : run 2 (A v) = 11943936*v+5543 := by
  exact (run.eq_2 (A v) 1).trans ((congrArg T (A1 v)).trans (As2 v))
private theorem As3 (v : Nat) : T (11943936*v+5543) = 17915904*v+8315 := by
  have e : (11943936*v+5543)%2=1 := by omega
  unfold T
  rw [e, if_neg (by decide : ¬ (1=0))]
  omega
private theorem A3 (v : Nat) : run 3 (A v) = 17915904*v+8315 := by
  exact (run.eq_2 (A v) 2).trans ((congrArg T (A2 v)).trans (As3 v))
private theorem As4 (v : Nat) : T (17915904*v+8315) = 26873856*v+12473 := by
  have e : (17915904*v+8315)%2=1 := by omega
  unfold T
  rw [e, if_neg (by decide : ¬ (1=0))]
  omega
private theorem A4 (v : Nat) : run 4 (A v) = 26873856*v+12473 := by
  exact (run.eq_2 (A v) 3).trans ((congrArg T (A3 v)).trans (As4 v))
private theorem As5 (v : Nat) : T (26873856*v+12473) = 40310784*v+18710 := by
  have e : (26873856*v+12473)%2=1 := by omega
  unfold T
  rw [e, if_neg (by decide : ¬ (1=0))]
  omega
private theorem A5 (v : Nat) : run 5 (A v) = 40310784*v+18710 := by
  exact (run.eq_2 (A v) 4).trans ((congrArg T (A4 v)).trans (As5 v))
private theorem As6 (v : Nat) : T (40310784*v+18710) = 20155392*v+9355 := by
  have e : (40310784*v+18710)%2=0 := by omega
  unfold T
  rw [e, if_pos (by decide :  (0=0))]
  omega
private theorem A6 (v : Nat) : run 6 (A v) = 20155392*v+9355 := by
  exact (run.eq_2 (A v) 5).trans ((congrArg T (A5 v)).trans (As6 v))
private theorem As7 (v : Nat) : T (20155392*v+9355) = 30233088*v+14033 := by
  have e : (20155392*v+9355)%2=1 := by omega
  unfold T
  rw [e, if_neg (by decide : ¬ (1=0))]
  omega
private theorem A7 (v : Nat) : run 7 (A v) = 30233088*v+14033 := by
  exact (run.eq_2 (A v) 6).trans ((congrArg T (A6 v)).trans (As7 v))
private theorem As8 (v : Nat) : T (30233088*v+14033) = 45349632*v+21050 := by
  have e : (30233088*v+14033)%2=1 := by omega
  unfold T
  rw [e, if_neg (by decide : ¬ (1=0))]
  omega
private theorem A8 (v : Nat) : run 8 (A v) = 45349632*v+21050 := by
  exact (run.eq_2 (A v) 7).trans ((congrArg T (A7 v)).trans (As8 v))
private theorem As9 (v : Nat) : T (45349632*v+21050) = 22674816*v+10525 := by
  have e : (45349632*v+21050)%2=0 := by omega
  unfold T
  rw [e, if_pos (by decide :  (0=0))]
  omega
private theorem A9 (v : Nat) : run 9 (A v) = 22674816*v+10525 := by
  exact (run.eq_2 (A v) 8).trans ((congrArg T (A8 v)).trans (As9 v))
private theorem As10 (v : Nat) : T (22674816*v+10525) = 34012224*v+15788 := by
  have e : (22674816*v+10525)%2=1 := by omega
  unfold T
  rw [e, if_neg (by decide : ¬ (1=0))]
  omega
private theorem A10 (v : Nat) : run 10 (A v) = 34012224*v+15788 := by
  exact (run.eq_2 (A v) 9).trans ((congrArg T (A9 v)).trans (As10 v))
private theorem As11 (v : Nat) : T (34012224*v+15788) = 17006112*v+7894 := by
  have e : (34012224*v+15788)%2=0 := by omega
  unfold T
  rw [e, if_pos (by decide :  (0=0))]
  omega
private theorem A11 (v : Nat) : run 11 (A v) = 17006112*v+7894 := by
  exact (run.eq_2 (A v) 10).trans ((congrArg T (A10 v)).trans (As11 v))
private theorem As12 (v : Nat) : T (17006112*v+7894) = 8503056*v+3947 := by
  have e : (17006112*v+7894)%2=0 := by omega
  unfold T
  rw [e, if_pos (by decide :  (0=0))]
  omega
private theorem A12 (v : Nat) : run 12 (A v) = 8503056*v+3947 := by
  exact (run.eq_2 (A v) 11).trans ((congrArg T (A11 v)).trans (As12 v))
private theorem As13 (v : Nat) : T (8503056*v+3947) = 12754584*v+5921 := by
  have e : (8503056*v+3947)%2=1 := by omega
  unfold T
  rw [e, if_neg (by decide : ¬ (1=0))]
  omega
private theorem A13 (v : Nat) : run 13 (A v) = 12754584*v+5921 := by
  exact (run.eq_2 (A v) 12).trans ((congrArg T (A12 v)).trans (As13 v))
private theorem As14 (v : Nat) : T (12754584*v+5921) = 19131876*v+8882 := by
  have e : (12754584*v+5921)%2=1 := by omega
  unfold T
  rw [e, if_neg (by decide : ¬ (1=0))]
  omega
private theorem A14 (v : Nat) : run 14 (A v) = 19131876*v+8882 := by
  exact (run.eq_2 (A v) 13).trans ((congrArg T (A13 v)).trans (As14 v))
private theorem As15 (v : Nat) : T (19131876*v+8882) = 9565938*v+4441 := by
  have e : (19131876*v+8882)%2=0 := by omega
  unfold T
  rw [e, if_pos (by decide :  (0=0))]
  omega
private theorem A15 (v : Nat) : run 15 (A v) = 9565938*v+4441 := by
  exact (run.eq_2 (A v) 14).trans ((congrArg T (A14 v)).trans (As15 v))
private theorem As16 (v : Nat) : T (9565938*v+4441) = 14348907*v+6662 := by
  have e : (9565938*v+4441)%2=1 := by omega
  unfold T
  rw [e, if_neg (by decide : ¬ (1=0))]
  omega
private theorem A16 (v : Nat) : run 16 (A v) = 14348907*v+6662 := by
  exact (run.eq_2 (A v) 15).trans ((congrArg T (A15 v)).trans (As16 v))
theorem A_protected (v j : Nat) (hj : j≤16) : A v ≤ run j (A v) := by
  have h : j=0 ∨ j=1 ∨ j=2 ∨ j=3 ∨ j=4 ∨ j=5 ∨ j=6 ∨ j=7 ∨ j=8 ∨ j=9 ∨ j=10 ∨ j=11 ∨ j=12 ∨ j=13 ∨ j=14 ∨ j=15 ∨ j=16 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [A0]; unfold A; omega
  · rw [A1]; unfold A; omega
  · rw [A2]; unfold A; omega
  · rw [A3]; unfold A; omega
  · rw [A4]; unfold A; omega
  · rw [A5]; unfold A; omega
  · rw [A6]; unfold A; omega
  · rw [A7]; unfold A; omega
  · rw [A8]; unfold A; omega
  · rw [A9]; unfold A; omega
  · rw [A10]; unfold A; omega
  · rw [A11]; unfold A; omega
  · rw [A12]; unfold A; omega
  · rw [A13]; unfold A; omega
  · rw [A14]; unfold A; omega
  · rw [A15]; unfold A; omega
  · rw [A16]; unfold A; omega
private theorem B0 (v : Nat) : run 0 (B v) = 6291456*v+2919 := by
  rw [run.eq_1]
  unfold B
  omega
private theorem Bs1 (v : Nat) : T (6291456*v+2919) = 9437184*v+4379 := by
  have e : (6291456*v+2919)%2=1 := by omega
  unfold T
  rw [e, if_neg (by decide : ¬ (1=0))]
  omega
private theorem B1 (v : Nat) : run 1 (B v) = 9437184*v+4379 := by
  exact (run.eq_2 (B v) 0).trans ((congrArg T (B0 v)).trans (Bs1 v))
private theorem Bs2 (v : Nat) : T (9437184*v+4379) = 14155776*v+6569 := by
  have e : (9437184*v+4379)%2=1 := by omega
  unfold T
  rw [e, if_neg (by decide : ¬ (1=0))]
  omega
private theorem B2 (v : Nat) : run 2 (B v) = 14155776*v+6569 := by
  exact (run.eq_2 (B v) 1).trans ((congrArg T (B1 v)).trans (Bs2 v))
private theorem Bs3 (v : Nat) : T (14155776*v+6569) = 21233664*v+9854 := by
  have e : (14155776*v+6569)%2=1 := by omega
  unfold T
  rw [e, if_neg (by decide : ¬ (1=0))]
  omega
private theorem B3 (v : Nat) : run 3 (B v) = 21233664*v+9854 := by
  exact (run.eq_2 (B v) 2).trans ((congrArg T (B2 v)).trans (Bs3 v))
private theorem Bs4 (v : Nat) : T (21233664*v+9854) = 10616832*v+4927 := by
  have e : (21233664*v+9854)%2=0 := by omega
  unfold T
  rw [e, if_pos (by decide :  (0=0))]
  omega
private theorem B4 (v : Nat) : run 4 (B v) = 10616832*v+4927 := by
  exact (run.eq_2 (B v) 3).trans ((congrArg T (B3 v)).trans (Bs4 v))
private theorem Bs5 (v : Nat) : T (10616832*v+4927) = 15925248*v+7391 := by
  have e : (10616832*v+4927)%2=1 := by omega
  unfold T
  rw [e, if_neg (by decide : ¬ (1=0))]
  omega
private theorem B5 (v : Nat) : run 5 (B v) = 15925248*v+7391 := by
  exact (run.eq_2 (B v) 4).trans ((congrArg T (B4 v)).trans (Bs5 v))
private theorem Bs6 (v : Nat) : T (15925248*v+7391) = 23887872*v+11087 := by
  have e : (15925248*v+7391)%2=1 := by omega
  unfold T
  rw [e, if_neg (by decide : ¬ (1=0))]
  omega
private theorem B6 (v : Nat) : run 6 (B v) = 23887872*v+11087 := by
  exact (run.eq_2 (B v) 5).trans ((congrArg T (B5 v)).trans (Bs6 v))
private theorem Bs7 (v : Nat) : T (23887872*v+11087) = 35831808*v+16631 := by
  have e : (23887872*v+11087)%2=1 := by omega
  unfold T
  rw [e, if_neg (by decide : ¬ (1=0))]
  omega
private theorem B7 (v : Nat) : run 7 (B v) = 35831808*v+16631 := by
  exact (run.eq_2 (B v) 6).trans ((congrArg T (B6 v)).trans (Bs7 v))
private theorem Bs8 (v : Nat) : T (35831808*v+16631) = 53747712*v+24947 := by
  have e : (35831808*v+16631)%2=1 := by omega
  unfold T
  rw [e, if_neg (by decide : ¬ (1=0))]
  omega
private theorem B8 (v : Nat) : run 8 (B v) = 53747712*v+24947 := by
  exact (run.eq_2 (B v) 7).trans ((congrArg T (B7 v)).trans (Bs8 v))
private theorem Bs9 (v : Nat) : T (53747712*v+24947) = 80621568*v+37421 := by
  have e : (53747712*v+24947)%2=1 := by omega
  unfold T
  rw [e, if_neg (by decide : ¬ (1=0))]
  omega
private theorem B9 (v : Nat) : run 9 (B v) = 80621568*v+37421 := by
  exact (run.eq_2 (B v) 8).trans ((congrArg T (B8 v)).trans (Bs9 v))
private theorem Bs10 (v : Nat) : T (80621568*v+37421) = 120932352*v+56132 := by
  have e : (80621568*v+37421)%2=1 := by omega
  unfold T
  rw [e, if_neg (by decide : ¬ (1=0))]
  omega
private theorem B10 (v : Nat) : run 10 (B v) = 120932352*v+56132 := by
  exact (run.eq_2 (B v) 9).trans ((congrArg T (B9 v)).trans (Bs10 v))
private theorem Bs11 (v : Nat) : T (120932352*v+56132) = 60466176*v+28066 := by
  have e : (120932352*v+56132)%2=0 := by omega
  unfold T
  rw [e, if_pos (by decide :  (0=0))]
  omega
private theorem B11 (v : Nat) : run 11 (B v) = 60466176*v+28066 := by
  exact (run.eq_2 (B v) 10).trans ((congrArg T (B10 v)).trans (Bs11 v))
private theorem Bs12 (v : Nat) : T (60466176*v+28066) = 30233088*v+14033 := by
  have e : (60466176*v+28066)%2=0 := by omega
  unfold T
  rw [e, if_pos (by decide :  (0=0))]
  omega
private theorem B12 (v : Nat) : run 12 (B v) = 30233088*v+14033 := by
  exact (run.eq_2 (B v) 11).trans ((congrArg T (B11 v)).trans (Bs12 v))
private theorem Bs13 (v : Nat) : T (30233088*v+14033) = 45349632*v+21050 := by
  have e : (30233088*v+14033)%2=1 := by omega
  unfold T
  rw [e, if_neg (by decide : ¬ (1=0))]
  omega
private theorem B13 (v : Nat) : run 13 (B v) = 45349632*v+21050 := by
  exact (run.eq_2 (B v) 12).trans ((congrArg T (B12 v)).trans (Bs13 v))
private theorem Bs14 (v : Nat) : T (45349632*v+21050) = 22674816*v+10525 := by
  have e : (45349632*v+21050)%2=0 := by omega
  unfold T
  rw [e, if_pos (by decide :  (0=0))]
  omega
private theorem B14 (v : Nat) : run 14 (B v) = 22674816*v+10525 := by
  exact (run.eq_2 (B v) 13).trans ((congrArg T (B13 v)).trans (Bs14 v))
private theorem Bs15 (v : Nat) : T (22674816*v+10525) = 34012224*v+15788 := by
  have e : (22674816*v+10525)%2=1 := by omega
  unfold T
  rw [e, if_neg (by decide : ¬ (1=0))]
  omega
private theorem B15 (v : Nat) : run 15 (B v) = 34012224*v+15788 := by
  exact (run.eq_2 (B v) 14).trans ((congrArg T (B14 v)).trans (Bs15 v))
private theorem Bs16 (v : Nat) : T (34012224*v+15788) = 17006112*v+7894 := by
  have e : (34012224*v+15788)%2=0 := by omega
  unfold T
  rw [e, if_pos (by decide :  (0=0))]
  omega
private theorem B16 (v : Nat) : run 16 (B v) = 17006112*v+7894 := by
  exact (run.eq_2 (B v) 15).trans ((congrArg T (B15 v)).trans (Bs16 v))
theorem B_protected (v j : Nat) (hj : j≤16) : B v ≤ run j (B v) := by
  have h : j=0 ∨ j=1 ∨ j=2 ∨ j=3 ∨ j=4 ∨ j=5 ∨ j=6 ∨ j=7 ∨ j=8 ∨ j=9 ∨ j=10 ∨ j=11 ∨ j=12 ∨ j=13 ∨ j=14 ∨ j=15 ∨ j=16 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [B0]; unfold B; omega
  · rw [B1]; unfold B; omega
  · rw [B2]; unfold B; omega
  · rw [B3]; unfold B; omega
  · rw [B4]; unfold B; omega
  · rw [B5]; unfold B; omega
  · rw [B6]; unfold B; omega
  · rw [B7]; unfold B; omega
  · rw [B8]; unfold B; omega
  · rw [B9]; unfold B; omega
  · rw [B10]; unfold B; omega
  · rw [B11]; unfold B; omega
  · rw [B12]; unfold B; omega
  · rw [B13]; unfold B; omega
  · rw [B14]; unfold B; omega
  · rw [B15]; unfold B; omega
  · rw [B16]; unfold B; omega
private theorem C0 (v : Nat) : run 0 (C v) = 7274496*v+3375 := by
  rw [run.eq_1]
  unfold C
  omega
private theorem Cs1 (v : Nat) : T (7274496*v+3375) = 10911744*v+5063 := by
  have e : (7274496*v+3375)%2=1 := by omega
  unfold T
  rw [e, if_neg (by decide : ¬ (1=0))]
  omega
private theorem C1 (v : Nat) : run 1 (C v) = 10911744*v+5063 := by
  exact (run.eq_2 (C v) 0).trans ((congrArg T (C0 v)).trans (Cs1 v))
private theorem Cs2 (v : Nat) : T (10911744*v+5063) = 16367616*v+7595 := by
  have e : (10911744*v+5063)%2=1 := by omega
  unfold T
  rw [e, if_neg (by decide : ¬ (1=0))]
  omega
private theorem C2 (v : Nat) : run 2 (C v) = 16367616*v+7595 := by
  exact (run.eq_2 (C v) 1).trans ((congrArg T (C1 v)).trans (Cs2 v))
private theorem Cs3 (v : Nat) : T (16367616*v+7595) = 24551424*v+11393 := by
  have e : (16367616*v+7595)%2=1 := by omega
  unfold T
  rw [e, if_neg (by decide : ¬ (1=0))]
  omega
private theorem C3 (v : Nat) : run 3 (C v) = 24551424*v+11393 := by
  exact (run.eq_2 (C v) 2).trans ((congrArg T (C2 v)).trans (Cs3 v))
private theorem Cs4 (v : Nat) : T (24551424*v+11393) = 36827136*v+17090 := by
  have e : (24551424*v+11393)%2=1 := by omega
  unfold T
  rw [e, if_neg (by decide : ¬ (1=0))]
  omega
private theorem C4 (v : Nat) : run 4 (C v) = 36827136*v+17090 := by
  exact (run.eq_2 (C v) 3).trans ((congrArg T (C3 v)).trans (Cs4 v))
private theorem Cs5 (v : Nat) : T (36827136*v+17090) = 18413568*v+8545 := by
  have e : (36827136*v+17090)%2=0 := by omega
  unfold T
  rw [e, if_pos (by decide :  (0=0))]
  omega
private theorem C5 (v : Nat) : run 5 (C v) = 18413568*v+8545 := by
  exact (run.eq_2 (C v) 4).trans ((congrArg T (C4 v)).trans (Cs5 v))
private theorem Cs6 (v : Nat) : T (18413568*v+8545) = 27620352*v+12818 := by
  have e : (18413568*v+8545)%2=1 := by omega
  unfold T
  rw [e, if_neg (by decide : ¬ (1=0))]
  omega
private theorem C6 (v : Nat) : run 6 (C v) = 27620352*v+12818 := by
  exact (run.eq_2 (C v) 5).trans ((congrArg T (C5 v)).trans (Cs6 v))
private theorem Cs7 (v : Nat) : T (27620352*v+12818) = 13810176*v+6409 := by
  have e : (27620352*v+12818)%2=0 := by omega
  unfold T
  rw [e, if_pos (by decide :  (0=0))]
  omega
private theorem C7 (v : Nat) : run 7 (C v) = 13810176*v+6409 := by
  exact (run.eq_2 (C v) 6).trans ((congrArg T (C6 v)).trans (Cs7 v))
private theorem Cs8 (v : Nat) : T (13810176*v+6409) = 20715264*v+9614 := by
  have e : (13810176*v+6409)%2=1 := by omega
  unfold T
  rw [e, if_neg (by decide : ¬ (1=0))]
  omega
private theorem C8 (v : Nat) : run 8 (C v) = 20715264*v+9614 := by
  exact (run.eq_2 (C v) 7).trans ((congrArg T (C7 v)).trans (Cs8 v))
private theorem Cs9 (v : Nat) : T (20715264*v+9614) = 10357632*v+4807 := by
  have e : (20715264*v+9614)%2=0 := by omega
  unfold T
  rw [e, if_pos (by decide :  (0=0))]
  omega
private theorem C9 (v : Nat) : run 9 (C v) = 10357632*v+4807 := by
  exact (run.eq_2 (C v) 8).trans ((congrArg T (C8 v)).trans (Cs9 v))
private theorem Cs10 (v : Nat) : T (10357632*v+4807) = 15536448*v+7211 := by
  have e : (10357632*v+4807)%2=1 := by omega
  unfold T
  rw [e, if_neg (by decide : ¬ (1=0))]
  omega
private theorem C10 (v : Nat) : run 10 (C v) = 15536448*v+7211 := by
  exact (run.eq_2 (C v) 9).trans ((congrArg T (C9 v)).trans (Cs10 v))
private theorem Cs11 (v : Nat) : T (15536448*v+7211) = 23304672*v+10817 := by
  have e : (15536448*v+7211)%2=1 := by omega
  unfold T
  rw [e, if_neg (by decide : ¬ (1=0))]
  omega
private theorem C11 (v : Nat) : run 11 (C v) = 23304672*v+10817 := by
  exact (run.eq_2 (C v) 10).trans ((congrArg T (C10 v)).trans (Cs11 v))
private theorem Cs12 (v : Nat) : T (23304672*v+10817) = 34957008*v+16226 := by
  have e : (23304672*v+10817)%2=1 := by omega
  unfold T
  rw [e, if_neg (by decide : ¬ (1=0))]
  omega
private theorem C12 (v : Nat) : run 12 (C v) = 34957008*v+16226 := by
  exact (run.eq_2 (C v) 11).trans ((congrArg T (C11 v)).trans (Cs12 v))
private theorem Cs13 (v : Nat) : T (34957008*v+16226) = 17478504*v+8113 := by
  have e : (34957008*v+16226)%2=0 := by omega
  unfold T
  rw [e, if_pos (by decide :  (0=0))]
  omega
private theorem C13 (v : Nat) : run 13 (C v) = 17478504*v+8113 := by
  exact (run.eq_2 (C v) 12).trans ((congrArg T (C12 v)).trans (Cs13 v))
private theorem Cs14 (v : Nat) : T (17478504*v+8113) = 26217756*v+12170 := by
  have e : (17478504*v+8113)%2=1 := by omega
  unfold T
  rw [e, if_neg (by decide : ¬ (1=0))]
  omega
private theorem C14 (v : Nat) : run 14 (C v) = 26217756*v+12170 := by
  exact (run.eq_2 (C v) 13).trans ((congrArg T (C13 v)).trans (Cs14 v))
private theorem Cs15 (v : Nat) : T (26217756*v+12170) = 13108878*v+6085 := by
  have e : (26217756*v+12170)%2=0 := by omega
  unfold T
  rw [e, if_pos (by decide :  (0=0))]
  omega
private theorem C15 (v : Nat) : run 15 (C v) = 13108878*v+6085 := by
  exact (run.eq_2 (C v) 14).trans ((congrArg T (C14 v)).trans (Cs15 v))
private theorem Cs16 (v : Nat) : T (13108878*v+6085) = 19663317*v+9128 := by
  have e : (13108878*v+6085)%2=1 := by omega
  unfold T
  rw [e, if_neg (by decide : ¬ (1=0))]
  omega
private theorem C16 (v : Nat) : run 16 (C v) = 19663317*v+9128 := by
  exact (run.eq_2 (C v) 15).trans ((congrArg T (C15 v)).trans (Cs16 v))
theorem C_protected (v j : Nat) (hj : j≤16) : C v ≤ run j (C v) := by
  have h : j=0 ∨ j=1 ∨ j=2 ∨ j=3 ∨ j=4 ∨ j=5 ∨ j=6 ∨ j=7 ∨ j=8 ∨ j=9 ∨ j=10 ∨ j=11 ∨ j=12 ∨ j=13 ∨ j=14 ∨ j=15 ∨ j=16 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [C0]; unfold C; omega
  · rw [C1]; unfold C; omega
  · rw [C2]; unfold C; omega
  · rw [C3]; unfold C; omega
  · rw [C4]; unfold C; omega
  · rw [C5]; unfold C; omega
  · rw [C6]; unfold C; omega
  · rw [C7]; unfold C; omega
  · rw [C8]; unfold C; omega
  · rw [C9]; unfold C; omega
  · rw [C10]; unfold C; omega
  · rw [C11]; unfold C; omega
  · rw [C12]; unfold C; omega
  · rw [C13]; unfold C; omega
  · rw [C14]; unfold C; omega
  · rw [C15]; unfold C; omega
  · rw [C16]; unfold C; omega

theorem triple (v : Nat) :
    0 < A v ∧ A v < B v ∧ B v < C v ∧ B v - A v = C v - B v ∧
    (A v)%3=0 ∧ (B v)%3=0 ∧ (C v)%3=0 ∧
    (∀ j ≤ 16, A v ≤ run j (A v) ∧ B v ≤ run j (B v) ∧ C v ≤ run j (C v)) ∧
    run 7 (A v) = run 12 (B v) := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  all_goals try (simp only [A, B, C]; omega)
  · intro j hj
    exact ⟨A_protected v j hj,B_protected v j hj,C_protected v j hj⟩
  · rw [A7,B12]
def AncestorProtected (y : Nat) : Prop :=
  ∀ j x, run j x = y → y ≤ x
def FullMinimum (y : Nat) : Prop :=
  ∀ j k x, run j x = run k y → y ≤ x
theorem ancestorProtected (y : Nat) (hy : y%3=0) : AncestorProtected y := by
  intro j x hx
  rw [ancestry j x y hx hy]
  have h : 0 < 2^j := Nat.pow_pos (by decide)
  exact Nat.le_mul_of_pos_left y h
theorem counterexampleFamily (v : Nat) :
    AncestorProtected (A v) ∧ AncestorProtected (B v) ∧ AncestorProtected (C v) ∧
    ¬ FullMinimum (B v) := by
  have h := triple v
  refine ⟨ancestorProtected _ (by unfold A; omega), ancestorProtected _ (by unfold B; omega),
    ancestorProtected _ (by unfold C; omega), ?_⟩
  intro hb
  have c := hb 7 12 (A v) (by rw [A7,B12])
  unfold A B at c
  omega
#print axioms counterexampleFamily
#print axioms triple
#print axioms ancestry
end Triple
