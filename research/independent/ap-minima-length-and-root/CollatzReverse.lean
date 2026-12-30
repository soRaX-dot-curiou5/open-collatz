/- Multi-odd inverse bound extending the previous CollatzScreen proof.
   Lean 4.24.0, Std only. Run lean -DwarningAsError=true CollatzReverse.lean. -/
/- Extension of the AP bounds to irregular lifts and arbitrary finite screening horizons.
   Includes the original CollatzAP.lean from soRaX-dot-curiou5/open-collatz
   revision 75784e735e12ed2b724354e42723e4037b135290.
   Check with lean -DwarningAsError=true CollatzScreen.lean (Lean 4.24.0). -/
/- Lean 4.24.0. Run with lean -DwarningAsError=true CollatzAP.lean.
   Necessary conditions on arithmetic progressions of full-component minima.
   Theorems lengthBound, rootRestriction, refined and ap4 through ap256. -/
import Std
namespace CollatzAP

def T (n : Nat) := if n % 2 = 0 then n / 2 else (3*n+1)/2

def run : Nat → Nat → Nat
  | 0, n => n
  | k+1, n => T (run k n)

def MinRoot (n : Nat) : Prop :=
  1 < n ∧ ∀ y i j : Nat, 0 < y → run i y = run j n → n ≤ y

def Block (x h L : Nat) := ∀ i : Nat, i < L → MinRoot (x + h*i)

theorem forward {n} (m : MinRoot n) (k) : n ≤ run k n := by
  have p : 0 < run k n := by
    induction k with
    | zero => exact Nat.lt_trans (by decide) m.1
    | succ k ih => rw [run]; unfold T; split <;> omega
  exact m.2 _ 0 k p rfl

theorem predBound {n j w} (m : MinRoot n) (e : run j n = w)
    (a : w % 3 = 2) : 3*n < 2*w := by
  have h := m.2 ((2*w-1)/3) 1 j (by omega) (by
    rw [e,run,run]; unfold T; split <;> omega)
  omega

theorem guard {n} (m : MinRoot n) : n%4 = 3 ∧ n%3 ≠ 2 := by
  have h := m.1
  have a := forward m 1
  have b := forward m 2
  change n ≤ T n at a
  change n ≤ T (T n) at b
  constructor
  · by_cases he : n%2=0
    · simp [T,he] at a; omega
    · apply Classical.byContradiction; intro hn
      have hh : (3*n+1)/2%2=0 := by omega
      simp [T,he,hh] at b
      omega
  · intro c; have := predBound (j:=0) m (w:=n) rfl c; omega

theorem base {x h L} (b : Block x h L) (l : 3 ≤ L) : 12 ∣ h := by
  have a := guard (b 0 (by omega))
  have c := guard (b 1 (by omega))
  have d := guard (b 2 (by omega))
  simp at a c d
  have q : ∀ x h : Fin 12, x.val%4=3 → x.val%3≠2 →
      (x.val+h.val)%4=3 → (x.val+h.val)%3≠2 →
      (x.val+h.val*2)%3≠2 → h.val=0 := by decide
  apply Nat.dvd_of_mod_eq_zero
  have r := q ⟨x%12,by omega⟩ ⟨h%12,by omega⟩
  simp only at r
  apply r <;> omega

theorem shift (v x u : Nat) (hu : u%2=1) :
    ∃ d : Nat, d%2=1 ∧ ∀ i, run v (x + 2^v*u*i) = run v x + d*i := by
  induction v with
  | zero => exact ⟨u,hu,by simp [run]⟩
  | succ v ih =>
    obtain ⟨d,hd,H⟩ := ih
    refine ⟨if run v x % 2 = 0 then d else 3*d, by split <;> omega, ?_⟩
    intro i
    rw [run,run,show 2^(v+1)*u*i = 2^v*u*(2*i) by rw [Nat.pow_succ]; ac_rfl,H]
    rw [show d*(2*i)=2*(d*i) by ac_rfl]
    unfold T
    split <;> split <;> (try simp only [Nat.mul_assoc]) <;> omega

theorem selectEven (s a d : Nat) (hd : d%2=1) :
    ∃ i w : Nat, i < 2^s ∧ a+d*i = 2^s*w := by
  induction s generalizing a with
  | zero => exact ⟨0,a,by decide,by simp⟩
  | succ s ih =>
    let b := a%2
    have hb : (a+d*b)%2=0 := by
      unfold b; rw [Nat.add_mod, Nat.mul_mod,hd]; omega
    obtain ⟨i,w,hi,e⟩ := ih ((a+d*b)/2)
    refine ⟨b+2*i,w,by rw [Nat.pow_succ]; unfold b; omega,?_⟩
    rw [Nat.mul_add,show d*(2*i)=2*(d*i) by ac_rfl,Nat.pow_succ,
      show 2^s*2*w=2*(2^s*w) by ac_rfl]
    omega


theorem grow (n : Nat) (v : Nat) :
    3*2^v*(run v n+1) ≤ 3^v*(n+2) ∨
    (2^v*(run v n+1) = 3^v*(n+1) ∧ (v=0 ∨ run v n%3=2)) := by

  induction v with
  | zero => right; simp [run]
  | succ v ih =>
    rw [run,Nat.pow_succ,Nat.pow_succ]
    have h : 2*(T (run v n)+1) ≤ 3*(run v n+1) := by unfold T; split <;> omega
    rcases ih with a|⟨a,_⟩
    · left
      calc
        _ = 3*2^v*(2*(T (run v n)+1)) := by ac_rfl
        _ ≤ 3*2^v*(3*(run v n+1)) := Nat.mul_le_mul_left _ h
        _ = 3*(3*2^v*(run v n+1)) := by ac_rfl
        _ ≤ 3*(3^v*(n+2)) := Nat.mul_le_mul_left _ a
        _ = _ := by ac_rfl
    · by_cases e : run v n%2=0
      · left
        have he : 2*(T (run v n)+1) = (run v n+1)+1 := by simp [T,e]; omega
        have pow : 2^v ≤ 3^v := Nat.pow_le_pow_left (by decide) v
        calc
          _ = 3*(2^v*(2*(T (run v n)+1))) := by ac_rfl
          _ = 3*(3^v*(n+1)+2^v) := by rw [he,Nat.mul_add,Nat.mul_one,a]
          _ ≤ 3*(3^v*(n+1)+3^v) := Nat.mul_le_mul_left _ (Nat.add_le_add_left pow _)
          _ = _ := by rw [← Nat.mul_succ,show (n+1).succ=n+2 by rfl]; ac_rfl
      · right
        have he : 2*(T (run v n)+1) = 3*(run v n+1) := by simp [T,e]; omega
        constructor
        · rw [Nat.mul_assoc, he, Nat.mul_left_comm, a]; ac_rfl
        · right; simp [T,e]; omega

theorem halve (s w : Nat) : run s (2^s*w) = w := by
  induction s generalizing w with
  | zero => simp [run]
  | succ s ih =>
    rw [Nat.pow_succ,Nat.mul_assoc,run,ih]
    simp [T]

theorem plus (s v n : Nat) : run (v+s) n = run s (run v n) := by
  induction s with
  | zero => rfl
  | succ s ih => rw [← Nat.add_assoc,run,ih,run]

theorem smallImpossible {A B D n w : Nat}
    (p : 0<A) (hw : n ≤ w)
    (hn : 7 ≤ n) (a : 3*A*(D*w+1) ≤ B*(n+2)) (c : 3*B ≤ 7*D*A) : False := by
  have r := Nat.mul_le_mul_right (n+2) c
  rw [Nat.mul_assoc 3,show 7*D*A*(n+2)=A*D*(7*(n+2)) by ac_rfl] at r
  have t := Nat.mul_le_mul_left (A*D) (show 7*(n+2) ≤ 9*w by omega)
  rw [show A*D*(9*w)=9*(A*(D*w)) by ac_rfl] at t
  rw [Nat.mul_assoc 3,Nat.mul_add,Nat.mul_one] at a
  omega

theorem bigImpossible {A B D n w k b : Nat}
    (p : 0<A) (pk : 0<k) (hn : A ≤ n+1) (hw : b*n ≤ k*w)
    (a : A*(D*w+1) = B*(n+1)) (c : k*B ≤ b*D*(A-1)) : False := by
  have r : (A-1)*(n+1) ≤ A*n := by
    rw [Nat.mul_add,Nat.mul_one]
    have q : (A-1)*n+n=A*n := by
      rw [← Nat.succ_mul,show (A-1).succ=A by omega]
    omega
  have z : k*(A*(D*w+1)) ≤ k*(A*(D*w)) := by
    calc
      _ = k*B*(n+1) := by rw [a,Nat.mul_assoc]
      _ ≤ b*D*(A-1)*(n+1) := Nat.mul_le_mul_right _ c
      _ = b*D*((A-1)*(n+1)) := by ac_rfl
      _ ≤ b*D*(A*n) := Nat.mul_le_mul_left _ r
      _ = D*A*(b*n) := by ac_rfl
      _ ≤ D*A*(k*w) := Nat.mul_le_mul_left _ hw
      _ = _ := by ac_rfl
  have := Nat.le_of_mul_le_mul_left (Nat.le_of_mul_le_mul_left z pk) p
  omega

theorem modPow (s : Nat) (e : s%2=0) : 2^s%3=1 := by
  obtain ⟨r,hr⟩ := Nat.dvd_of_mod_eq_zero e
  rw [hr,Nat.pow_mul]
  clear e hr
  induction r with
  | zero => rfl
  | succ r ih => rw [Nat.pow_succ,Nat.mul_mod,ih]

theorem pick {x u L v s : Nat} (hu : u%2=1) (hl : 2^s ≤ L)
    (b : Block x (2^v*u) L) :
    ∃ i w, MinRoot (x+2^v*u*i) ∧ run v (x+2^v*u*i) = 2^s*w ∧
      run (v+s) (x+2^v*u*i) = w := by
  obtain ⟨d,hd,e⟩ := shift v x u hu
  obtain ⟨i,w,hi,f⟩ := selectEven s (run v x) d hd
  exact ⟨i,w,b i (Nat.lt_of_lt_of_le hi hl),(e i).trans f,by rw [plus,e,f,halve]⟩

theorem forced {n v s w : Nat} (m : MinRoot n)
    (e : run v n = 2^s*w) (f : run (v+s) n = w)
    (c : 3*3^v ≤ 7*2^s*2^v) :
    2^v ∣ n+1 ∧ 2^v*(2^s*w+1)=3^v*(n+1) ∧ (v=0 ∨ 2^s*w%3=2) := by
  have hw := forward m (v+s)
  rw [f] at hw
  have a := grow n v
  rw [e] at a
  rcases a with z|⟨z,g⟩
  · have h7 : 7 ≤ n := by
      have g := guard m
      have ne : n ≠ 3 := by
        intro hh
        subst n
        exact (by decide : ¬ 3 ≤ run 4 3) (forward m 4)
      omega
    exact False.elim (smallImpossible (Nat.pow_pos (by decide)) hw h7 z c)
  · have cop : (2^v).Coprime (3^v) := Nat.Coprime.pow v v (by decide)
    exact ⟨cop.dvd_of_dvd_mul_left ⟨_,z.symm⟩,z,g⟩

theorem rootRestriction {x u L v s : Nat} (hu : u%2=1) (hl : 2^s ≤ L)
    (b : Block x (2^v*u) L) (c : 3*3^v ≤ 7*2^s*2^v) :
    2^v ∣ x+1 := by
  obtain ⟨i,w,m,e,f⟩ := pick hu hl b
  have a := (forced m e f c).1
  rw [Nat.add_right_comm,Nat.mul_assoc] at a
  exact (Nat.dvd_add_iff_left (Nat.dvd_mul_right _ _)).mpr a

theorem lengthBound {x u L v s : Nat} (hu : u%2=1) (hv : 0<v)
    (b : Block x (2^v*u) L)
    (h : if s%2=0 then 2*3^v ≤ 3*2^s*(2^v-1) else 3^v ≤ 2^s*(2^v-1)) :
    L < 2^s := by
  apply Nat.lt_of_not_ge
  intro hl
  obtain ⟨i,w,m,e,f⟩ := pick hu hl b
  have c : 3*3^v ≤ 7*2^s*2^v := by
    have q := Nat.mul_le_mul_left (2^s) (Nat.sub_le (2^v) 1)
    rw [Nat.mul_assoc]
    split at h
    · rw [Nat.mul_assoc] at h; omega
    · omega
  obtain ⟨div,a,g⟩ := forced m e f c
  have p : 0 < 2^v := Nat.pow_pos (by decide)
  have hn := Nat.le_of_dvd (Nat.zero_lt_succ _) div
  split at h
  · rename_i hs
    have r := g.resolve_left (by omega)
    rw [Nat.mul_mod,modPow s hs,Nat.one_mul,Nat.mod_mod] at r
    exact bigImpossible p (by decide) hn (Nat.le_of_lt (predBound m f r)) a h
  · exact bigImpossible (k:=1) (b:=1) p (by decide) hn
      (by simp; rw [← f]; exact forward m _) a (by simpa using h)

def test (s v : Nat) : Prop :=
  if s%2=0 then 2*3^v ≤ 3*2^s*(2^v-1) else 3^v ≤ 2^s*(2^v-1)

instance (s v : Nat) : Decidable (test s v) := by unfold test; infer_instance

theorem powerDiv {x h L s : Nat} (b : Block x h L) (l : 3 ≤ L) (hl : 2^s ≤ L)
    (k : Nat) (check : ∀ j : Fin k, 2 ≤ j.val → test s j.val) : 2^k ∣ h := by
  induction k with
  | zero => simp
  | succ k ih =>
    by_cases low : k < 2
    · exact Nat.dvd_trans (Nat.pow_dvd_pow 2 (show k+1 ≤ 2 by omega))
        (Nat.dvd_trans (show 2^2 ∣ 12 by decide) (base b l))
    obtain ⟨u,e⟩ := ih (fun j => check ⟨j.val,by omega⟩)
    subst h
    by_cases even : u%2=0
    · obtain ⟨t,ht⟩ := Nat.dvd_of_mod_eq_zero even
      exact ⟨t,by rw [ht,Nat.pow_succ,Nat.mul_assoc]⟩
    · have a : test s k := check ⟨k,by omega⟩ (by simp; omega)
      exact False.elim (Nat.not_lt_of_ge hl (lengthBound (by omega) (by omega) b a))

theorem gap {x h L s k : Nat} (b : Block x h L) (l : 3 ≤ L) (hl : 2^s ≤ L)
    (check : ∀ j : Fin k, 2 ≤ j.val → test s j.val) : 3*2^k ∣ h := by
  have cop : Nat.Coprime 3 (2^k) := Nat.Coprime.pow 1 k (by decide : Nat.Coprime 3 2)
  exact cop.mul_dvd_of_dvd_of_dvd (Nat.dvd_trans (by decide : 3 ∣ 12) (base b l))
    (powerDiv b l hl k check)

theorem refined {x h L s k : Nat} (b : Block x h L) (l : 3 ≤ L) (hl : 2^s ≤ L)
    (check : ∀ j : Fin k, 2 ≤ j.val → test s j.val)
    (c : 3*3^k ≤ 7*2^s*2^k) :
    3*2^k ∣ h ∧ (3*2^(k+1) ∣ h ∨ 2^k ∣ x+1) := by
  have g := gap b l hl check
  refine ⟨g,?_⟩
  obtain ⟨t,e⟩ := g
  subst h
  by_cases he : t%2=0
  · obtain ⟨u,eq⟩ := Nat.dvd_of_mod_eq_zero he
    exact Or.inl ⟨u,by rw [eq,Nat.pow_succ]; ac_rfl⟩
  · rw [show 3*2^k*t=2^k*(3*t) by ac_rfl] at b
    exact Or.inr (rootRestriction (by omega) hl b c)

theorem ap4 {x h L : Nat} (b : Block x h L) (l : 4 ≤ L) :
    96 ∣ h ∧ (192 ∣ h ∨ 32 ∣ x+1) :=
  refined (k:=5) (s:=2) b (by omega) l (by decide) (by decide)

theorem ap8 {x h L : Nat} (b : Block x h L) (l : 8 ≤ L) :
    192 ∣ h ∧ (384 ∣ h ∨ 64 ∣ x+1) :=
  refined (k:=6) (s:=3) b (by omega) l (by decide) (by decide)

theorem ap16 {x h L : Nat} (b : Block x h L) (l : 16 ≤ L) :
    768 ∣ h ∧ (1536 ∣ h ∨ 256 ∣ x+1) :=
  refined (k:=8) (s:=4) b (by omega) l (by decide) (by decide)

theorem ap32 {x h L : Nat} (b : Block x h L) (l : 32 ≤ L) :
    1536 ∣ h ∧ (3072 ∣ h ∨ 512 ∣ x+1) :=
  refined (k:=9) (s:=5) b (by omega) l (by decide) (by decide)

theorem ap64 {x h L : Nat} (b : Block x h L) (l : 64 ≤ L) :
    12288 ∣ h ∧ (24576 ∣ h ∨ 4096 ∣ x+1) :=
  refined (k:=12) (s:=6) b (by omega) l (by decide) (by decide)

theorem ap256 {x h L : Nat} (b : Block x h L) (l : 256 ≤ L) :
    98304 ∣ h ∧ (196608 ∣ h ∨ 32768 ∣ x+1) :=
  refined (k:=15) (s:=8) b (by omega) l (by decide) (by decide)

#print axioms base
#print axioms lengthBound
#print axioms rootRestriction
#print axioms refined
#print axioms ap4
#print axioms ap8
#print axioms ap16
#print axioms ap32
#print axioms ap64
#print axioms ap256
end CollatzAP
namespace CollatzAP

theorem oddWindow (k z : Nat) (d : 2^k ∣ z+1) :
    ∀ j, j ≤ k → z ≤ run j z := by
  induction k generalizing z with
  | zero =>
    intro j hj
    have : j=0 := by omega
    simp [this,run]
  | succ k ih =>
    obtain ⟨a,e⟩ := d
    rw [Nat.pow_succ, Nat.mul_right_comm] at e
    have odd : z%2 ≠ 0 := by omega
    have t : 2*(T z+1)=3*(z+1) := by simp [T,odd]; omega
    have dv : 2^k ∣ T z + 1 := by
      refine ⟨a*3,?_⟩
      rw [← Nat.mul_assoc]
      omega
    intro j hj
    cases j with
    | zero => exact Nat.le_refl _
    | succ j =>
      rw [Nat.add_comm,plus]
      exact Nat.le_trans (by omega : z ≤ T z) (ih (T z) dv j (by omega))

def seed (t : Nat) := 15 + 192*t
def lower (t : Nat) := 13 + 162*t

theorem six (t : Nat) :
    (∀ j, j ≤ 6 → seed t ≤ run j (seed t)) ∧
    run 6 (seed t) = 20+243*t ∧ run 1 (lower t) = 20+243*t := by
  have a : run 0 (seed t) = 15+192*t := rfl
  have a1 : run 1 (seed t) = 23+288*t := by rw [run,a]; unfold T; split <;> omega
  have a2 : run 2 (seed t) = 35+432*t := by rw [run,a1]; unfold T; split <;> omega
  have a3 : run 3 (seed t) = 53+648*t := by rw [run,a2]; unfold T; split <;> omega
  have a4 : run 4 (seed t) = 80+972*t := by rw [run,a3]; unfold T; split <;> omega
  have a5 : run 5 (seed t) = 40+486*t := by rw [run,a4]; unfold T; split <;> omega
  have a6 : run 6 (seed t) = 20+243*t := by rw [run,a5]; unfold T; split <;> omega
  refine ⟨?_,a6,?_⟩
  · intro j hj
    have casesj : j=0 ∨ j=1 ∨ j=2 ∨ j=3 ∨ j=4 ∨ j=5 ∨ j=6 := by omega
    have initial : seed t = 15+192*t := rfl
    rcases casesj with h|h|h|h|h|h|h <;> subst j <;> omega
  · rw [run,run]; unfold lower T; split <;> omega

theorem incoming (i y : Nat) (d : run i y % 3 = 0) : run i y ≤ y := by
  induction i with
  | zero => exact Nat.le_refl _
  | succ i ih =>
    rw [run] at d ⊢
    unfold T at d ⊢
    split at d
    · have := ih (by omega)
      split <;> omega
    · omega

theorem separation (K B : Nat) :
    ∃ n y : Nat, B < n ∧ 1 < n ∧ 0 < y ∧ y < n ∧
      (∀ j, j ≤ K+6 → n ≤ run j n) ∧
      (∀ i z, run i z = n → n ≤ z) ∧
      run 1 y = run 6 n ∧ ¬ MinRoot n := by
  obtain ⟨i,w,_,eq⟩ := selectEven K (21+243*B) 243 (by decide)
  let t := B+i
  have h : B ≤ t := by unfold t; omega
  have dv : 2^K ∣ (20+243*t)+1 := by
    refine ⟨w,?_⟩
    unfold t
    omega
  obtain ⟨a,b,c⟩ := six t
  have small : lower t < seed t := by unfold lower seed; omega
  have pos : 0 < lower t := by unfold lower; omega
  refine ⟨seed t,lower t,by unfold seed; omega,by unfold seed; omega,pos,small,?_,?_,c.trans b.symm,?_⟩
  · intro j hj
    by_cases q : j ≤ 6
    · exact a j q
    · have u := a 6 (by decide)
      rw [b] at u
      rw [show j=6+(j-6) by omega,plus,b]
      exact Nat.le_trans u (oddWindow K _ dv _ (by omega))
  · intro i z e
    rw [← e]
    apply incoming
    rw [e]; unfold seed; omega
  · intro m
    exact Nat.not_le_of_gt small (m.2 _ 1 6 pos (c.trans b.symm))

#print axioms separation

/-- For each index residue, allow a different nonnegative lift. -/
def Covered (x v s : Nat) : Prop :=
  ∀ i, i < 2^s → ∃ q, MinRoot (x+2^v*(i+2^s*q))

theorem pickCovered {x v s : Nat} (b : Covered x v s) :
    ∃ i w, MinRoot (x+2^v*i) ∧ run v (x+2^v*i) = 2^s*w ∧
      run (v+s) (x+2^v*i) = w := by
  obtain ⟨d,hd,e⟩ := shift v x 1 (by decide)
  simp only [Nat.mul_one] at e
  obtain ⟨i,w,hi,f⟩ := selectEven s (run v x) d hd
  obtain ⟨q,m⟩ := b i hi
  have z : run v (x+2^v*(i+2^s*q)) = 2^s*(w+d*q) := by
    rw [e,Nat.mul_add,← Nat.add_assoc,f,Nat.mul_add]; ac_rfl
  exact ⟨_,_,m,z,by rw [plus,z,halve]⟩

theorem coveredRoot {x v s : Nat} (b : Covered x v s)
    (c : 3*3^v ≤ 7*2^s*2^v) : 2^v ∣ x+1 := by
  obtain ⟨i,w,m,e,f⟩ := pickCovered b
  have a := (forced m e f c).1
  rw [Nat.add_right_comm] at a
  exact (Nat.dvd_add_iff_left (Nat.dvd_mul_right _ _)).mpr a

theorem missing {x v s : Nat} (hv : 0<v) (h : test s v) : ¬ Covered x v s := by
  intro b
  unfold test at h
  obtain ⟨i,w,m,e,f⟩ := pickCovered b
  have c : 3*3^v ≤ 7*2^s*2^v := by
    have q := Nat.mul_le_mul_left (2^s) (Nat.sub_le (2^v) 1)
    rw [Nat.mul_assoc]
    split at h
    · rw [Nat.mul_assoc] at h; omega
    · omega
  obtain ⟨div,a,g⟩ := forced m e f c
  have p : 0 < 2^v := Nat.pow_pos (by decide)
  have hn := Nat.le_of_dvd (Nat.zero_lt_succ _) div
  split at h
  · rename_i hs
    have r := g.resolve_left (by omega)
    rw [Nat.mul_mod,modPow s hs,Nat.one_mul,Nat.mod_mod] at r
    exact bigImpossible p (by decide) hn (Nat.le_of_lt (predBound m f r)) a h
  · exact bigImpossible (k:=1) (b:=1) p (by decide) hn
      (by simp; rw [← f]; exact forward m _) a (by simpa using h)


theorem missing64 (x : Nat) :
    ∃ i, i < 4 ∧ ∀ q, ¬ MinRoot (x+16*(i+4*q)) := by
  apply Classical.byContradiction
  intro h
  apply missing (x:=x) (s:=2) (v:=4) (by decide) (by decide)
  intro i hi
  apply Classical.byContradiction
  intro hq
  exact h ⟨i,hi,fun q m => hq ⟨q,m⟩⟩

#print axioms missing
#print axioms coveredRoot
#print axioms missing64
end CollatzAP
namespace CollatzAP

theorem oddChain (k a : Nat) (ha : 0<a) :
    run k (2^k*a-1) = 3^k*a-1 := by
  induction k generalizing a with
  | zero => simp [run]
  | succ k ih =>
    have pos : 0 < 2^k*a := Nat.mul_pos (Nat.pow_pos (by decide)) ha
    have h : T (2^(k+1)*a-1) = 2^k*(3*a)-1 := by
      rw [Nat.pow_succ,show 2^k*2*a=2*(2^k*a) by ac_rfl,
          show 2^k*(3*a)=3*(2^k*a) by ac_rfl]
      unfold T; split <;> omega
    rw [show k+1=1+k by omega,plus,show 1+k=k+1 by omega]
    change run k (T (2^(k+1)*a-1)) = _
    rw [h,ih (3*a) (by omega),Nat.pow_succ]; ac_rfl

theorem reverseBound {n w j k : Nat} (m : MinRoot n)
    (f : run j n=w) (hk : 0<k) (d : 3^k ∣ w+1) :
    3^k*(n+1) ≤ 2^k*(w+1) := by
  obtain ⟨a,e⟩ := d
  have ha : 0<a := by
    apply Nat.pos_of_ne_zero
    intro h; rw [h,Nat.mul_zero] at e; omega
  have pp : 2 ≤ 2^k := by
    have h := Nat.pow_le_pow_right (show 0<2 by decide) (show 1≤k by omega)
    exact h
  have hp : 0<2^k*a-1 := by
    have := Nat.mul_le_mul_right a pp
    omega
  have r := m.2 _ k j hp (by rw [oddChain k a ha,f,← e]; omega)
  have h : n+1 ≤ 2^k*a := by omega
  rw [e]
  calc
    _ ≤ 3^k*(2^k*a) := Nat.mul_le_mul_left _ h
    _ = _ := by ac_rfl

theorem multiImpossible {A B C D E N w : Nat}
    (hp : 0<E) (ha : 0<A) (hn : A ≤ N)
    (f : A*(D*w+1)=B*N) (g : C*N ≤ E*(w+1))
    (h : E*(B+D) ≤ A*D*C) : False := by
  have a := Nat.mul_le_mul_right N h
  have b := Nat.mul_le_mul_left (A*D) g
  rw [show A*D*(E*(w+1))=E*(A*(D*w+D)) by rw [show D*w+D=D*(w+1) by rw [Nat.mul_add,Nat.mul_one]]; ac_rfl] at b
  have eq : A*(D*w+D)+A = B*N+A*D := by
    rw [Nat.mul_add] at f ⊢
    simp only [Nat.mul_one] at f
    omega
  have q := Nat.mul_le_mul_left D hn
  rw [Nat.mul_comm D A] at q
  have t : A*(D*w+D) < (B+D)*N := by
    rw [Nat.add_mul]
    omega
  have t2 := Nat.mul_lt_mul_of_pos_left t hp
  have chain : E*((B+D)*N) ≤ E*(A*(D*w+D)) := by
    calc
      _ = E*(B+D)*N := by ac_rfl
      _ ≤ A*D*C*N := a
      _ = A*D*(C*N) := by ac_rfl
      _ ≤ _ := b
  omega

theorem multiMissing {x v s k : Nat} (hk : 0<k) (kv : k≤v)
    (hmod : 3^k ∣ 2^s-1) (c : 3*3^v ≤ 7*2^s*2^v)
    (r : 2^k*(3^v+2^s) ≤ 2^v*2^s*3^k) : ¬ Covered x v s := by
  intro b
  obtain ⟨i,w,m,e,f⟩ := pickCovered b
  obtain ⟨d,a,_⟩ := forced m e f c
  have p : 0<2^v := Nat.pow_pos (by decide)
  have q : 0<2^s := Nat.pow_pos (by decide)
  have dv : 3^k ∣ 2^v*(2^s*w+1) := by
    rw [a]
    exact Nat.dvd_mul_right_of_dvd (Nat.pow_dvd_pow 3 kv) _
  have cop : (3^k).Coprime (2^v) := Nat.Coprime.pow k v (by decide)
  have z := cop.dvd_of_dvd_mul_left dv
  have z2 : 3^k ∣ 2^s*(w+1) := by
    have h := Nat.dvd_add z hmod
    rwa [show 2^s*w+1+(2^s-1)=2^s*(w+1) by rw [Nat.mul_add,Nat.mul_one]; omega] at h
  have cop2 : (3^k).Coprime (2^s) := Nat.Coprime.pow k s (by decide)
  have zz := cop2.dvd_of_dvd_mul_left z2
  exact multiImpossible (Nat.pow_pos (by decide)) p
    (Nat.le_of_dvd (Nat.zero_lt_succ _) d) a (reverseBound m f hk zz) r

theorem blockCovered {x v u L s : Nat} (hu : u%2=1)
    (hl : 2^s ≤ L) (b : Block x (2^v*u) L) :
    Covered x v s := by
  -- Multiplication by odd u permutes residues; use a lift whose index is below the horizon.
  intro i hi
  obtain ⟨j,w,hj,e⟩ := selectEven s (2^s-i) u hu
  have eq : u*j=i+2^s*(w-1) := by
    have wp : 0<w := by
      by_cases z : w=0
      · rw [z,Nat.mul_zero] at e; omega
      · omega
    have h : 2^s*(w-1)+2^s = 2^s*w := by
      rw [← Nat.mul_succ,show (w-1).succ=w by omega]
    omega
  refine ⟨w-1,?_⟩
  rw [← eq,← Nat.mul_assoc]
  exact b j (Nat.lt_of_lt_of_le hj hl)

theorem ap64strong {x h L : Nat} (b : Block x h L) (l : 64 ≤ L) :
    24576 ∣ h := by
  obtain ⟨t,e⟩ := (ap64 b l).1
  subst h
  by_cases u : t%2=0
  · obtain ⟨q,hq⟩ := Nat.dvd_of_mod_eq_zero u
    exact ⟨q,by omega⟩
  · have b' : Block x (2^12*(3*t)) L := by
      have e : 2^12*(3*t)=12288*t := by omega
      rw [e]; exact b
    exact False.elim (multiMissing (x:=x) (v:=12) (s:=6) (k:=2)
      (by decide) (by decide) (by decide) (by decide) (by decide)
      (blockCovered (by omega) l b'))

theorem missing262144 (x : Nat) :
    ∃ i, i < 64 ∧ ∀ q, ¬ MinRoot (x+4096*(i+64*q)) := by
  apply Classical.byContradiction
  intro h
  apply multiMissing (x:=x) (v:=12) (s:=6) (k:=2)
    (by decide) (by decide) (by decide) (by decide) (by decide)
  intro i hi
  apply Classical.byContradiction
  intro hq
  exact h ⟨i,hi,fun q m => hq ⟨q,m⟩⟩

#print axioms reverseBound
#print axioms multiMissing
#print axioms ap64strong
#print axioms missing262144

theorem gapStronger {x h L s v k : Nat}
    (b : Block x h L) (l : 3 ≤ L) (hl : 2^s ≤ L)
    (check : ∀ j : Fin v, 2 ≤ j.val → test s j.val)
    (hk : 0<k) (kv : k≤v) (hmod : 3^k ∣ 2^s-1)
    (c : 3*3^v ≤ 7*2^s*2^v)
    (r : 2^k*(3^v+2^s) ≤ 2^v*2^s*3^k) :
    3*2^(v+1) ∣ h := by
  obtain ⟨t,e⟩ := gap b l hl check
  subst h
  by_cases he : t%2=0
  · obtain ⟨q,hq⟩ := Nat.dvd_of_mod_eq_zero he
    exact ⟨q,by rw [hq,Nat.pow_succ]; ac_rfl⟩
  · rw [show 3*2^v*t=2^v*(3*t) by ac_rfl] at b
    exact False.elim (multiMissing (x:=x) hk kv hmod c r (blockCovered (by omega) hl b))

theorem ap4096strong {x h L : Nat} (b : Block x h L) (l : 4096 ≤ L) :
    25165824 ∣ h :=
  gapStronger (s:=12) (v:=22) (k:=2) b (by omega) l
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

theorem ap262144strong {x h L : Nat} (b : Block x h L) (l : 262144 ≤ L) :
    25769803776 ∣ h :=
  gapStronger (s:=18) (v:=32) (k:=3) b (by omega) l
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

#print axioms gapStronger
#print axioms ap4096strong
#print axioms ap262144strong
end CollatzAP
