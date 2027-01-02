import Std
namespace CycleRuns

def T (n : Nat) := if n % 2 = 0 then n / 2 else (3*n+1)/2

def run : Nat → Nat → Nat
  | 0, n => n
  | k+1, n => T (run k n)

def EvenPath : Nat → Nat → Prop
| 0,_ => True
| k+1,n => EvenPath k n ∧ run k n%2=0

def OddPath : Nat → Nat → Prop
| 0,_ => True
| k+1,n => OddPath k n ∧ run k n%2=1

theorem evenExact (k n : Nat) (h : EvenPath k n) : n=2^k*run k n := by
  induction k with
  | zero => simp [run]
  | succ k ih =>
    obtain ⟨h0,h1⟩ := h
    have a := ih h0
    have e : 2*T (run k n)=run k n := by simp [T,h1]; omega
    rw [Nat.pow_succ,run,Nat.mul_assoc,e]
    exact a

theorem oddExact (k n : Nat) (h : OddPath k n) :
    2^k*(run k n+1)=3^k*(n+1) := by
  induction k with
  | zero => simp [run]
  | succ k ih =>
    obtain ⟨h0,h1⟩ := h
    have a := ih h0
    have e : 2*(T (run k n)+1)=3*(run k n+1) := by
      unfold T; split <;> omega
    rw [Nat.pow_succ,Nat.mul_assoc,run,e,Nat.mul_left_comm,a,Nat.pow_succ]
    ac_rfl


-- Integer numerator of the correction bound for an odd run of length r.
def A (m : Nat) : Nat → Nat
  | 0 => m
  | r+1 => 3*A m r+2^r

theorem Aidentity (m r : Nat) : A m r+2^r=3^r*(m+1) := by
  induction r with
  | zero => simp [A]
  | succ r ih =>
    rw [A,Nat.pow_succ 2,Nat.pow_succ 3]
    calc
      _ = 3*(A m r+2^r) := by simp [Nat.mul_add]; omega
      _ = _ := by rw [ih]; ac_rfl

theorem Aform (m r : Nat) : A m r=3^r*m+(3^r-2^r) := by
  have h := Aidentity m r
  rw [Nat.mul_add,Nat.mul_one] at h
  have hle : 2^r≤3^r := Nat.pow_le_pow_left (by decide) _
  omega

theorem blockBound (m r s x y : Nat) (hm : m≤x)
    (ho : OddPath r x) (he : EvenPath s (run r x))
    (hy : run s (run r x)=y) :
    (m*2^(r+s))*y≤A m r*x := by
  have e := evenExact s (run r x) he
  rw [hy] at e
  have o := oddExact r x ho
  rw [e,Nat.mul_add,Nat.mul_one,Nat.mul_add,Nat.mul_one,←Nat.mul_assoc,←Nat.pow_add] at o
  have hp : 2^r≤3^r := Nat.pow_le_pow_left (by decide) _
  have h : 2^(r+s)*y=3^r*x+(3^r-2^r) := by omega
  rw [Nat.mul_assoc,h,Nat.mul_add,Aform,Nat.add_mul]
  have hb := Nat.mul_le_mul_left (3^r-2^r) hm
  calc
    _ = (3^r*m)*x+(3^r-2^r)*m := by ac_rfl
    _ ≤ _ := Nat.add_le_add_left hb _

abbrev Block := Nat × Nat

def Valid (m : Nat) : List Block → Nat → Nat → Prop
  | [], x,y => x=y
  | b::bs,x,y => ∃ z, m≤x ∧ OddPath b.1 x ∧ EvenPath b.2 (run b.1 x) ∧
      run b.2 (run b.1 x)=z ∧ Valid m bs z y

def L : List Block → Nat
  | [] => 0
  | b::bs => b.1+b.2+L bs

def P (m : Nat) : List Block → Nat
  | [] => 1
  | b::bs => A m b.1*P m bs

theorem chainBound (m : Nat) (bs : List Block) (x y : Nat) (hv : Valid m bs x y) :
    (m^bs.length*2^(L bs))*y≤P m bs*x := by
  induction bs generalizing x y with
  | nil =>
    change x=y at hv
    subst y
    simp [L,P]
  | cons b bs ih =>
    obtain ⟨z,hm,ho,he,hz,ht⟩ := hv
    have h1 := blockBound m b.1 b.2 x z hm ho he hz
    have h2 := ih z y ht
    let c := m*2^(b.1+b.2)
    let C := m^bs.length*2^(L bs)
    let a := A m b.1
    let B := P m bs
    change c*z≤a*x at h1
    change C*y≤B*z at h2
    have h3 := Nat.mul_le_mul_left c h2
    have h4 := Nat.mul_le_mul_left B h1
    simp only [List.length_cons,L,P,Nat.pow_succ m,Nat.pow_add]
    calc
      _ = c*(C*y) := by dsimp [c,C]; simp only [Nat.pow_add]; ac_rfl
      _ ≤ c*(B*z) := h3
      _ = B*(c*z) := by ac_rfl
      _ ≤ B*(a*x) := h4
      _ = _ := by dsimp [a,B]; ac_rfl

theorem cycleBound (m : Nat) (bs : List Block) (x : Nat) (hx : 0<x)
    (hv : Valid m bs x x) : m^bs.length*2^(L bs)≤P m bs :=
  Nat.le_of_mul_le_mul_right (chainBound m bs x x hv) hx

-- A balancing move at fixed total number of odd departures.
theorem growth (m b d : Nat) : 2^d*A m b≤A m (b+d) := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [Nat.pow_succ,Nat.add_succ,A]
    calc
      _ = 2*(2^d*A m b) := by ac_rfl
      _ ≤ 2*A m (b+d) := Nat.mul_le_mul_left 2 ih
      _ ≤ _ := Nat.le_trans (Nat.mul_le_mul_right _ (by decide : 2≤3)) (Nat.le_add_right _ _)

theorem exchange (m a b : Nat) (h : b≤a) :
    A m (a+1)*A m b≤A m a*A m (b+1) := by
  have hg := growth m b (a-b)
  have he : b+(a-b)=a := by omega
  rw [he] at hg
  have h0 := Nat.mul_le_mul_left (2^b) hg
  have hp : 2^b*2^(a-b)=2^a := by rw [←Nat.pow_add,he]
  rw [←Nat.mul_assoc,hp] at h0
  rw [A,A,Nat.add_mul,Nat.mul_add]
  calc
    _ = 3*(A m a*A m b)+2^a*A m b := by ac_rfl
    _ ≤ 3*(A m a*A m b)+2^b*A m a := Nat.add_le_add_left h0 _
    _ = _ := by ac_rfl

#print axioms cycleBound
#print axioms exchange
end CycleRuns
