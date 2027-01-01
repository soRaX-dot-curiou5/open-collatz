import Std
namespace RelativeNet

def T (n : Nat) := if n%2=0 then n/2 else (3*n+1)/2
def run : Nat → Nat → Nat
  | 0,n => n
  | k+1,n => T (run k n)

theorem run_add (k j n : Nat) : run (j+k) n=run k (run j n) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [← Nat.add_assoc,run,ih,run]

theorem halve (k n : Nat) : run k (2^k*n)=n := by
  induction k generalizing n with
  | zero => simp [run]
  | succ k ih => rw [Nat.pow_succ,Nat.mul_assoc,run,ih]; simp [T]

theorem positiveUnit (n : Nat) (hp : 0<n) :
    ∃ j, 0<run j n ∧ run j n%3≠0 ∧ run j n≤2*n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases h : n%3=0
    · by_cases he : n%2=0
      · have p : 0<T n := by simp [T,he]; omega
        have q : T n<n := by simp [T,he]; omega
        obtain ⟨j,hp,hu,hb⟩ := ih (T n) q p
        refine ⟨1+j,by rw [run_add]; exact hp,by rw [run_add]; exact hu,?_⟩
        rw [run_add]
        change run j (T n) ≤ 2*n
        omega
      · exact ⟨1,by change 0<T n; simp [T,he]; omega,
          by change T n%3≠0; simp [T,he]; omega,
          by change T n≤2*n; simp [T,he]; omega⟩
    · exact ⟨0,hp,h,by change n≤2*n; omega⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 10000 in
theorem unit81 (w : Nat) (h : w%3≠0) :
    ∃ t : Nat, t<54 ∧ (2^t*w)%81=80 := by
  have hfin : ∀ r : Fin 81, r.val%3≠0 →
      ∃ t : Fin 54, (2^t.val*r.val)%81=80 := by decide
  have q : (w%81)%3≠0 := by omega
  obtain ⟨t,ht⟩ := hfin ⟨w%81,by omega⟩ q
  refine ⟨t.val,t.isLt,?_⟩
  rw [Nat.mul_mod]
  rw [Nat.mul_mod] at ht
  simpa using ht

theorem band (w X : Nat) (hp : 0<w) (hx : w≤X) :
    ∃ q, 2^q*w≤X ∧ X<2^(q+1)*w := by
  induction X with
  | zero => omega
  | succ X ih =>
    by_cases h : w≤X
    · obtain ⟨q,a,b⟩ := ih h
      by_cases h' : X+1<2^(q+1)*w
      · exact ⟨q,by omega,h'⟩
      · refine ⟨q+1,by omega,?_⟩
        rw [Nat.pow_succ]
        have hh : 2^(q+1)*2*w=2*(2^(q+1)*w) := by ac_rfl
        rw [hh]
        omega
    · refine ⟨0,by simpa using hx,?_⟩
      simp; omega

theorem oddBlock (k a : Nat) (ha : 0<a) :
    run k (2^k*a-1)=3^k*a-1 := by
  induction k generalizing a with
  | zero => simp [run]
  | succ k ih =>
    have hp : 0<2^k*a := Nat.mul_pos (Nat.pow_pos (by decide)) ha
    have f : T (2^(k+1)*a-1)=2^k*(3*a)-1 := by
      rw [Nat.pow_succ,show 2^k*2*a=2*(2^k*a) by ac_rfl,
        show 2^k*(3*a)=3*(2^k*a) by ac_rfl]
      unfold T; split <;> omega
    calc
      run (k+1) (2^(k+1)*a-1) = run (1+k) (2^(k+1)*a-1) := by rw [Nat.add_comm 1 k]
      _ = run k (T (2^(k+1)*a-1)) := by rw [run_add]; rfl
      _ = 3^(k+1)*a-1 := by rw [f,ih (3*a) (by omega),Nat.pow_succ]; ac_rfl

theorem netPoints (a : Nat) (ha : 0<a) :
    run 5 (96*a-4)=81*a-1 ∧
    run 2 (108*a-2)=81*a-1 ∧
    run 7 (128*a-8)=81*a-1 ∧
    run 4 (144*a-4)=81*a-1 := by
  have p1 := oddBlock 3 (3*a) (by omega)
  have p2 := oddBlock 1 (27*a) (by omega)
  have p3 := oddBlock 4 a ha
  have p4 := oddBlock 2 (9*a) (by omega)
  refine ⟨?_,?_,?_,?_⟩
  · have h : 96*a-4=2^2*(2^3*(3*a)-1) := by omega
    rw [h,show (5:Nat)=2+3 by decide,run_add,halve,p1]
    omega
  · have h : 108*a-2=2^1*(2^1*(27*a)-1) := by omega
    rw [h,show (2:Nat)=1+1 by decide,run_add,halve,p2]
    omega
  · have h : 128*a-8=2^3*(2^4*a-1) := by omega
    rw [h,show (7:Nat)=3+4 by decide,run_add,halve,p3]
  · have h : 144*a-4=2^2*(2^2*(9*a)-1) := by omega
    rw [h,show (4:Nat)=2+2 by decide,run_add,halve,p4]
    omega

theorem scaleBound {d b c X : Nat} (h : 27*c≤32*b) (hx : d*b≤X) :
    27*(d*c)≤32*X := by
  have h1 := Nat.mul_le_mul_left d h
  have h2 := Nat.mul_le_mul_left 32 hx
  rw [show d*(27*c)=27*(d*c) by ac_rfl,
      show d*(32*b)=32*(d*b) by ac_rfl] at h1
  omega

theorem choosePoint (a d X : Nat) (ha : 0<a)
    (lo : d*(81*a-1)≤X) (hi : X≤d*(2*(81*a-1))) :
    ∃ b j, X≤d*b ∧ 27*(d*b)≤32*X ∧ run j b=81*a-1 := by
  obtain ⟨p1,p2,p3,p4⟩ := netPoints a ha
  by_cases h0 : X≤d*(81*a-1)
  · exact ⟨81*a-1,0,h0,scaleBound (by omega) lo,rfl⟩
  by_cases h1 : X≤d*(96*a-4)
  · exact ⟨96*a-4,5,h1,scaleBound (by omega) lo,p1⟩
  by_cases h2 : X≤d*(108*a-2)
  · exact ⟨108*a-2,2,h2,scaleBound (b:=96*a-4) (by omega) (by omega),p2⟩
  by_cases h3 : X≤d*(128*a-8)
  · exact ⟨128*a-8,7,h3,scaleBound (b:=108*a-2) (by omega) (by omega),p3⟩
  by_cases h4 : X≤d*(144*a-4)
  · exact ⟨144*a-4,4,h4,scaleBound (b:=128*a-8) (by omega) (by omega),p4⟩
  exact ⟨2*(81*a-1),1,hi,scaleBound (b:=144*a-4) (by omega) (by omega),by exact halve 1 (81*a-1)⟩

theorem coverage (a X : Nat) (ha : 0<a) (hx : 81*a-1≤X) :
    ∃ n j, X≤n ∧ 27*n≤32*X ∧ run j n=81*a-1 := by
  obtain ⟨q,lo,hi⟩ := band (81*a-1) X (by omega) hx
  have h : X≤2^q*(2*(81*a-1)) := by
    rw [← Nat.mul_assoc,← Nat.pow_succ]
    exact Nat.le_of_lt hi
  obtain ⟨b,j,bl,bh,bj⟩ := choosePoint a (2^q) X ha lo h
  exact ⟨2^q*b,q+j,bl,bh,by rw [run_add,halve,bj]⟩

theorem everyComponent (seed : Nat) (hp : 0<seed) :
    ∃ j t, t<54 ∧ 0<run j seed ∧ run j seed≤2*seed ∧ ∀ X, 2^t*run j seed≤X →
      ∃ n i, X≤n ∧ 27*n≤32*X ∧ run i n=run j seed := by
  obtain ⟨j,wpos,hu,wb⟩ := positiveUnit seed hp
  obtain ⟨t,tt,eq⟩ := unit81 (run j seed) hu
  let w := 2^t*run j seed
  have ea : w=81*((w+1)/81)-1 := by
    change w%81=80 at eq
    omega
  have ap : 0<(w+1)/81 := by
    change w%81=80 at eq
    omega
  refine ⟨j,t,tt,wpos,wb,?_⟩
  intro X hx
  change w≤X at hx
  obtain ⟨n,i,nl,nh,ni⟩ := coverage ((w+1)/81) X ap (by omega)
  refine ⟨n,i+t,nl,nh,?_⟩
  rw [run_add,ni,← ea]
  exact halve t (run j seed)

theorem uniformThreshold (seed X : Nat) (hp : 0<seed)
    (hx : 2^54*seed≤X) :
    ∃ n i j, X≤n ∧ 27*n≤32*X ∧ run i n=run j seed := by
  obtain ⟨j,t,ht,_,hw,net⟩ := everyComponent seed hp
  have p : 2^t≤2^53 := Nat.pow_le_pow_right (by decide) (by omega)
  have a := Nat.mul_le_mul_right (run j seed) p
  have b := Nat.mul_le_mul_left (2^53) hw
  have c : 2^53*(2*seed)=2^54*seed := by rw [← Nat.mul_assoc,← Nat.pow_succ]
  rw [c] at b
  obtain ⟨n,i,lo,hi,e⟩ := net X (by omega)
  exact ⟨n,i,j,lo,hi,e⟩

#print axioms uniformThreshold
#print axioms unit81
#print axioms coverage
#print axioms everyComponent
end RelativeNet
