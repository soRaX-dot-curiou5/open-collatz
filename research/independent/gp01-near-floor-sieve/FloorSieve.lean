import Std
namespace FloorSieve

def T (n : Nat) := if n%2=0 then n/2 else (3*n+1)/2
def run : Nat → Nat → Nat
  | 0,n => n
  | k+1,n => T (run k n)
def odds : Nat → Nat → Nat
  | 0,_ => 0
  | k+1,n => odds k n + run k n%2

theorem stepShift (x h : Nat) :
    T (x+2*h)=T x+(if x%2=0 then h else 3*h) := by
  have hp : (x+2*h)%2=x%2 := by omega
  unfold T
  rw [hp]
  split <;> omega

theorem runShift (k s q : Nat) :
    run k (s+2^k*q)=run k s+3^(odds k s)*q := by
  induction k generalizing q with
  | zero => simp [run,odds]
  | succ k ih =>
    rw [run,run,odds,Nat.pow_succ]
    have he : s+2^k*2*q=s+2^k*(2*q) := by rw [Nat.mul_assoc]
    rw [he,ih]
    have hprod : 3^(odds k s)*(2*q)=2*(3^(odds k s)*q) := by ac_rfl
    rw [hprod,stepShift]
    have hp : run k s%2=0 ∨ run k s%2=1 := by omega
    rcases hp with h|h
    · simp [h]
    · simp [h,Nat.pow_succ,Nat.mul_comm,Nat.mul_left_comm]

-- Every predecessor at any clock of y lies at or above m.
def inverseFloor (m y : Nat) : Prop :=
  ∀ z k, run k z=y → m≤z

-- Every future point of y lies at or above m.
def forwardFloor (m y : Nat) : Prop := ∀ k, m≤run k y

theorem inverseWitness (m y k s r : Nat) (h : inverseFloor m y)
    (hheight : 3*y<4*m) (hr : run k s=r)
    (hsmall : 4*s<3*r)
    (hslope : 4*2^k≤3*3^(odds k s))
    (hres : y%3^(odds k s)=r)
    : False := by
  let q := y/3^(odds k s)
  have hy : y=r+3^(odds k s)*q := by
    have he := Nat.mod_add_div y (3^(odds k s))
    rw [hres] at he
    exact he.symm
  have he : run k (s+2^k*q)=y := by rw [runShift,hr,←hy]
  have hlo := h (s+2^k*q) k he
  have hq := Nat.mul_le_mul_right q hslope
  have hz : 4*(s+2^k*q)<3*y := by
    rw [hy,Nat.mul_add,Nat.mul_add,← Nat.mul_assoc,← Nat.mul_assoc]
    omega
  omega

def excluded (y : Nat) : Bool :=
  y%3==2 || y%27==13 || y%243==76 || y%243==91 ||
  y%729==724 || y%729==103 || y%729==496 || y%729==604 || y%729==433

theorem inverseSieve (m y : Nat) (h : inverseFloor m y)
    (hheight : 3*y<4*m) : excluded y=false := by
  cases e : excluded y
  · rfl
  · exfalso
    simp only [excluded, Bool.or_eq_true, beq_iff_eq] at e
    rcases e with ((((((((e|e)|e)|e)|e)|e)|e)|e)|e)
    · exact inverseWitness m y 1 1 2 h hheight (by decide) (by decide) (by decide) e
    · exact inverseWitness m y 4 7 13 h hheight (by decide) (by decide) (by decide) e
    · exact inverseWitness m y 7 39 76 h hheight (by decide) (by decide) (by decide) e
    · exact inverseWitness m y 7 47 91 h hheight (by decide) (by decide) (by decide) e
    · exact inverseWitness m y 9 507 724 h hheight (by decide) (by decide) (by decide) e
    · exact inverseWitness m y 9 71 103 h hheight (by decide) (by decide) (by decide) e
    · exact inverseWitness m y 9 347 496 h hheight (by decide) (by decide) (by decide) e
    · exact inverseWitness m y 9 423 604 h hheight (by decide) (by decide) (by decide) e
    · exact inverseWitness m y 9 303 433 h hheight (by decide) (by decide) (by decide) e

theorem forwardSieve (m y : Nat) (h : forwardFloor m y)
    (hh : 3*y+1<4*m) : y%4=3 := by
  have h1 := h 1
  have h2 := h 2
  change m≤T y at h1
  change m≤T (T y) at h2
  have hor : y%4=0 ∨ y%4=1 ∨ y%4=2 ∨ y%4=3 := by omega
  rcases hor with h0|h1'|h2'|h3
  · have he : y%2=0 := by omega
    simp [T,he] at h1
    omega
  · have ho : y%2≠0 := by omega
    have he : ((3*y+1)/2)%2=0 := by omega
    simp [T,ho,he] at h2
    omega
  · have he : y%2=0 := by omega
    simp [T,he] at h1
    omega
  · exact h3

theorem forwardFour (m y : Nat) (h : forwardFloor m y)
    (hh : 3*y+1<4*m) : y%16≠3 := by
  intro he
  have hy : y=3+16*(y/16) := by
    have hd := Nat.mod_add_div y 16
    omega
  have hr : run 4 y=2+9*(y/16) := by
    conv => lhs; rw [hy]
    exact runShift 4 3 (y/16)
  have hm := h 4
  rw [hr] at hm
  omega

def allows (y : Nat) : Bool := (y%4==3) && !(y%16==3) && !excluded y

theorem floorSieve (m y : Nat) (hi : inverseFloor m y) (hf : forwardFloor m y)
    (hh : 3*y+1<4*m) : allows y=true := by
  have h1 := inverseSieve m y hi (by omega)
  have h2 := forwardSieve m y hf hh
  have h3 := forwardFour m y hf hh
  simp [allows,h1,h2,h3]


theorem runAdd (k j n : Nat) : run (k+j) n=run j (run k n) := by
  induction j with
  | zero => rfl
  | succ j ih => rw [Nat.add_succ,run,ih,run]

def sameComponent (x y : Nat) : Prop :=
  ∃ k j, run k x=run j y

def componentFloor (m y : Nat) : Prop :=
  ∀ z, sameComponent z y → m≤z

theorem componentSieve (m y : Nat) (h : componentFloor m y)
    (hh : 3*y+1<4*m) : allows y=true := by
  apply floorSieve m y
  · intro z k hz
    exact h z ⟨k,0,hz⟩
  · intro k
    exact h (run k y) ⟨0,k,rfl⟩
  · exact hh

theorem allowsPeriodic (y : Nat) : allows (y%11664)=allows y := by
  unfold allows excluded
  rw [Nat.mod_mod_of_dvd y (by decide : 4∣11664),
      Nat.mod_mod_of_dvd y (by decide : 16∣11664),
      Nat.mod_mod_of_dvd y (by decide : 3∣11664),
      Nat.mod_mod_of_dvd y (by decide : 27∣11664),
      Nat.mod_mod_of_dvd y (by decide : 243∣11664),
      Nat.mod_mod_of_dvd y (by decide : 729∣11664)]

set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
theorem countBlock0 : (List.range' 0 1458).countP allows = 168 := by decide
theorem countBlock1 : (List.range' 1458 1458).countP allows = 167 := by decide
theorem countBlock2 : (List.range' 2916 1458).countP allows = 168 := by decide
theorem countBlock3 : (List.range' 4374 1458).countP allows = 167 := by decide
theorem countBlock4 : (List.range' 5832 1458).countP allows = 170 := by decide
theorem countBlock5 : (List.range' 7290 1458).countP allows = 167 := by decide
theorem countBlock6 : (List.range' 8748 1458).countP allows = 169 := by decide
theorem countBlock7 : (List.range' 10206 1458).countP allows = 168 := by decide

theorem allowedCount : (List.range 11664).countP allows = 1344 := by
  rw [List.range_eq_range']
  rw [← List.range'_append_1 (s:=0) (m:=1458) (n:=10206), List.countP_append, countBlock0]
  rw [← List.range'_append_1 (s:=1458) (m:=1458) (n:=8748), List.countP_append, countBlock1]
  rw [← List.range'_append_1 (s:=2916) (m:=1458) (n:=7290), List.countP_append, countBlock2]
  rw [← List.range'_append_1 (s:=4374) (m:=1458) (n:=5832), List.countP_append, countBlock3]
  rw [← List.range'_append_1 (s:=5832) (m:=1458) (n:=4374), List.countP_append, countBlock4]
  rw [← List.range'_append_1 (s:=7290) (m:=1458) (n:=2916), List.countP_append, countBlock5]
  rw [← List.range'_append_1 (s:=8748) (m:=1458) (n:=1458), List.countP_append, countBlock6]
  rw [countBlock7]
#print axioms componentSieve
#print axioms allowsPeriodic
#print axioms allowedCount
end FloorSieve
