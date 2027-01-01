/- One block of odd departures, exact inverse clock classification.
   Includes the modular lemmas from the earlier DY01 proof at
   8464f7c2adf6473df57b292eeec3e3d24190ac3e. Lean 4.24.0, Std only. -/
import Std
namespace CollatzAP

def T (n : Nat) := if n % 2 = 0 then n / 2 else (3*n+1)/2

def run : Nat → Nat → Nat
  | 0, n => n
  | k+1, n => T (run k n)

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


namespace Dyadic

theorem primeLift (k : Nat) :
    ∃ c : Nat, c%3=1 ∧ 2^(2*3^k)=1+3^(k+1)*c := by
  induction k with
  | zero => exact ⟨1,by decide,by decide⟩
  | succ k ih =>
    obtain ⟨c,hc,e⟩ := ih
    let m := 3^(k+1)
    have hm : m%3=0 := by unfold m; rw [Nat.pow_succ,Nat.mul_mod]; simp
    let d := c+m*c*c+(m/3)*m*c*c*c
    have hdiv : m = 3*(m/3) := by omega
    have hmod : d%3=1 := by
      unfold d
      have h1 : (m*c*c)%3=0 := by exact Nat.mod_eq_zero_of_dvd (Nat.dvd_mul_right_of_dvd (Nat.dvd_mul_right_of_dvd (Nat.dvd_of_mod_eq_zero hm) _) _)
      have h2 : ((m/3)*m*c*c*c)%3=0 := by
        have z : 3 ∣ m := Nat.dvd_of_mod_eq_zero hm
        apply Nat.mod_eq_zero_of_dvd
        exact Nat.dvd_mul_right_of_dvd (Nat.dvd_mul_right_of_dvd (Nat.dvd_mul_right_of_dvd (Nat.dvd_mul_left_of_dvd z _) _) _) _
      omega
    refine ⟨d,hmod,?_⟩
    rw [Nat.pow_succ 3 k,← Nat.mul_assoc,Nat.pow_mul,e,Nat.pow_succ 3 (k+1)]
    change (1+m*c)^3=1+m*3*d
    unfold d
    -- cube expansion
    calc
      _ = 1+3*m*c+3*m*m*c*c+m*m*m*c*c*c := by grind
      _ = 1+m*3*(c+m*c*c+(m/3)*m*c*c*c) := by
        have h : m*m*m*c*c*c = m*3*((m/3)*m*c*c*c) := by grind
        grind

theorem residueLift {m x a c : Nat} (hm : 0<m) (hm3 : m%3=0)
    (hc : c%3=1) (hx : x%3≠0) (e : x%m=a%m) :
    ∃ j : Nat, j<3 ∧ (x*(1+m*c)^j)%(m*3)=a%(m*3) := by
  have base : x = x%m + m*(x/m) := (Nat.mod_add_div x m).symm
  have basea : a = x%m + m*(a/m) := by rw [e,Nat.mod_add_div]
  have step : (x*c)%3≠0 := by rw [Nat.mul_mod,hc,Nat.mul_one,Nat.mod_mod]; exact hx
  have select : ∃ j : Fin 3, (x/m + x*c*j.val)%3 = (a/m)%3 := by
    have finite : ∀ p q r : Fin 3, q.val≠0 → ∃ j : Fin 3, (p.val+q.val*j.val)%3=r.val := by decide
    obtain ⟨j,h⟩ := finite ⟨(x/m)%3,by omega⟩ ⟨(x*c)%3,by omega⟩ ⟨(a/m)%3,by omega⟩ step
    exact ⟨j,by simpa [Nat.add_mod,Nat.mul_mod] using h⟩
  obtain ⟨j,hj⟩ := select
  have pow : ∃ b : Nat, x*(1+m*c)^j.val = x+m*(x*c*j.val)+m*3*b := by
    have jj : j.val=0 ∨ j.val=1 ∨ j.val=2 := by omega
    rcases jj with h|h|h
    · exact ⟨0,by simp [h]⟩
    · exact ⟨0,by simp [h]; grind⟩
    · refine ⟨x*(m/3)*c*c,?_⟩
      rw [h]
      have d : m=3*(m/3) := by omega
      have f : m*m*c*c*x=m*3*(x*(m/3)*c*c) := by grind
      grind
  obtain ⟨b,hb⟩ := pow
  refine ⟨j.val,j.isLt,?_⟩
  rw [hb,Nat.add_mul_mod_self_left]
  -- normalise both sides to common low residue plus m times quotient mod 3
  have eq1 : x+m*(x*c*j.val)=x%m+m*(x/m+x*c*j.val) := by grind
  rw [eq1,basea]
  have H (z : Nat) : (x%m+m*z)%(m*3)=(x%m%(m*3)+m*(z%3))%(m*3) := by
    rw [Nat.add_mod (x%m) (m*z),Nat.mul_mod_mul_left]
  rw [H,H,hj]

theorem powUnit (t : Nat) : 2^t%3≠0 := by
  induction t with
  | zero => decide
  | succ t ih =>
    rw [Nat.pow_succ,Nat.mul_mod]
    have h : 2^t%3=1 ∨ 2^t%3=2 := by omega
    rcases h with h|h <;> rw [h] <;> decide

theorem unitReach (k a w : Nat) (ha : a%3≠0) (hw : w%3≠0) :
    ∃ t : Nat, t<2*3^k ∧ (2^t*w)%(3^(k+1)) = a%(3^(k+1)) := by
  induction k with
  | zero =>
    by_cases h : w%3=a%3
    · exact ⟨0,by decide,by simpa using h⟩
    · refine ⟨1,by decide,?_⟩
      rw [Nat.pow_one,Nat.pow_one,Nat.mul_mod]
      have h1 : w%3=1 ∨ w%3=2 := by omega
      rcases h1 with h1|h1 <;> rw [h1] <;> simp <;> omega
  | succ k ih =>
    obtain ⟨t,ht,e⟩ := ih
    obtain ⟨c,hc,p⟩ := primeLift k
    have hm : 3^(k+1)%3=0 := by rw [Nat.pow_succ,Nat.mul_mod]; simp
    have hx : (2^t*w)%3≠0 := by
      have h2 := powUnit t
      rw [Nat.mul_mod]
      have h3 : 2^t%3=1 ∨ 2^t%3=2 := by omega
      have h4 : w%3=1 ∨ w%3=2 := by omega
      rcases h3 with h3|h3 <;> rcases h4 with h4|h4 <;> rw [h3,h4] <;> decide
    obtain ⟨j,hjlt,hj⟩ := residueLift (Nat.pow_pos (by decide)) hm hc hx e
    refine ⟨t+(2*3^k)*j,?_,?_⟩
    · have h := Nat.mul_le_mul_left (2*3^k) (show j≤2 by omega)
      rw [Nat.pow_succ]
      grind
    · rw [Nat.pow_add,Nat.pow_mul,p,Nat.pow_succ 3 (k+1)]
      rw [show 2^t*(1+3^(k+1)*c)^j*w = 2^t*w*(1+3^(k+1)*c)^j by ac_rfl]
      exact hj

theorem period (k : Nat) : ∃ p : Nat, 0<p ∧ 2^p%(3^(k+1))=1 := by
  obtain ⟨c,_,h⟩ := primeLift k
  refine ⟨2*3^k,Nat.mul_pos (by decide) (Nat.pow_pos (by decide)),?_⟩
  rw [h,Nat.add_mul_mod_self_left]
  have h3 : 1<3^(k+1) := by
    rw [Nat.pow_succ]
    have h : 0<3^k := Nat.pow_pos (by decide)
    omega
  exact Nat.mod_eq_of_lt h3



theorem pow2mod3 (n : Nat) : 2^n%3 = (if n%2=0 then 1 else 2) := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [Nat.pow_succ,Nat.mul_mod,ih]
    split <;> split <;> omega

theorem linearPow {M c : Nat} (hM : M%3=0) (q : Nat) :
    ∃ z, (1+M*c)^q=1+M*(c*q)+M*3*z := by
  induction q with
  | zero => exact ⟨0,by simp⟩
  | succ q ih =>
    obtain ⟨z,hz⟩ := ih
    refine ⟨z*(1+M*c)+(M/3)*c*c*q,?_⟩
    have h : M=3*(M/3) := by omega
    have h1 : M*M*c*c*q=M*3*((M/3)*c*c*q) := by grind
    rw [Nat.pow_succ,hz]
    grind

theorem orderExact (k t : Nat) :
    2^t%(3^(k+1))=1 ↔ 2*3^k ∣ t := by
  induction k generalizing t with
  | zero =>
    rw [pow2mod3]
    split <;> simp_all [Nat.dvd_iff_mod_eq_zero]
  | succ k ih =>
    obtain ⟨c,hc,e⟩ := primeLift k
    let M := 3^(k+1)
    let P := 2*3^k
    have hM : M%3=0 := by unfold M; rw [Nat.pow_succ,Nat.mul_mod]; simp
    have Mpos : 0<M := Nat.pow_pos (by decide)
    have Ppos : 0<P := Nat.mul_pos (by decide) (Nat.pow_pos (by decide))
    have M1 : 1<M := by rw [show M=3^k*3 by rfl]; have h : 0<3^k := Nat.pow_pos (by decide); omega
    have big : 3^(k+1+1)=M*3 := rfl
    have pp : 2*3^(k+1)=P*3 := by unfold P; rw [Nat.pow_succ]; ac_rfl
    rw [big,pp]
    constructor
    · intro h
      have small : 2^t%M=1 := by
        have a := Nat.mod_mod_of_dvd (2^t) (Nat.dvd_mul_right M 3)
        rw [h,Nat.mod_eq_of_lt M1] at a
        exact a.symm
      obtain ⟨q,eq⟩ := (ih t).mp small
      change t=P*q at eq
      rw [eq,Nat.pow_mul,e] at h
      obtain ⟨z,hz⟩ := linearPow hM (c:=c) q
      rw [hz,Nat.add_mul_mod_self_left] at h
      have h1 : (1+M*(c*q))%(M*3)=(1+M*(c*q%3))%(M*3) := by
        rw [Nat.add_mod 1 (M*(c*q)),Nat.mul_mod_mul_left]
        rw [Nat.add_mod 1 (M*(c*q%3)),Nat.mul_mod_mul_left,Nat.mod_mod]
      rw [h1] at h
      have hlt : 1+M*(c*q%3)<M*3 := by
        have a := Nat.mul_le_mul_left M (show c*q%3≤2 by omega)
        omega
      rw [Nat.mod_eq_of_lt hlt] at h
      have zmod : c*q%3=0 := by
        by_cases hz : c*q%3=0
        · exact hz
        · have hpp := Nat.mul_pos Mpos (show 0<c*q%3 by omega)
          omega
      rw [Nat.mul_mod,hc,Nat.one_mul,Nat.mod_mod] at zmod
      obtain ⟨v,hv⟩ := Nat.dvd_of_mod_eq_zero zmod
      exact ⟨v,by rw [eq,hv]; ac_rfl⟩
    · rintro ⟨v,hv⟩
      rw [hv,show P*3*v=P*(3*v) by ac_rfl,Nat.pow_mul,e]
      obtain ⟨z,hz⟩ := linearPow hM (c:=c) (3*v)
      rw [hz,Nat.add_mul_mod_self_left,show M*(c*(3*v))=(M*3)*(c*v) by ac_rfl,Nat.add_mul_mod_self_left]
      exact Nat.mod_eq_of_lt (by omega)


theorem mulCong {m a b : Nat} (h : a%m=b%m) (z : Nat) :
    (z*a)%m=(z*b)%m := by rw [Nat.mul_mod z a,Nat.mul_mod z b,h]

theorem minusOneSquare (m : Nat) (hm : 2≤m) :
    ((m-1)*(m-1))%m=1 := by
  have e : (m-1)*(m-1)=1+m*(m-2) := by
    have a : m-1+1=m := by omega
    have b : m-2+2=m := by omega
    grind
  rw [e,Nat.add_mul_mod_self_left]
  exact Nat.mod_eq_of_lt (by omega)

theorem cancelMinusOne {m z : Nat} (hm : 2≤m)
    (h : (z*(m-1))%m=m-1) : z%m=1 := by
  have q := mulCong (m:=m) (a:=z*(m-1)) (b:=m-1)
      (by rw [h,Nat.mod_eq_of_lt (show m-1<m by omega)]) (m-1)
  rw [show (m-1)*(z*(m-1))=z*((m-1)*(m-1)) by ac_rfl,
      Nat.mul_mod z ((m-1)*(m-1)),minusOneSquare m hm,Nat.mul_one,Nat.mod_mod] at q
  exact q

theorem twoLegal {k w b c : Nat} (le : b≤c)
    (hb : (2^b*w)%3^(k+1)=3^(k+1)-1)
    (hc : (2^c*w)%3^(k+1)=3^(k+1)-1) :
    2*3^k ∣ c-b := by
  let m := 3^(k+1)
  have hm : 2≤m := by unfold m; rw [Nat.pow_succ]; have h : 0<3^k := Nat.pow_pos (by decide); omega
  have e : 2^c*w=2^(c-b)*(2^b*w) := by
    rw [← Nat.mul_assoc,← Nat.pow_add,show c-b+b=c by omega]
  change (2^b*w)%m=m-1 at hb
  change (2^c*w)%m=m-1 at hc
  have eq := mulCong (m:=m) (a:=2^b*w) (b:=m-1)
      (by rw [hb,Nat.mod_eq_of_lt (show m-1<m by omega)]) (2^(c-b))
  rw [← e,hc] at eq
  exact (orderExact k (c-b)).mp (cancelMinusOne hm eq.symm)

theorem legalClass (k w : Nat) (hw : w%3≠0) :
    ∃ b, b<2*3^k ∧ ∀ c, ((2^c*w)%3^(k+1)=3^(k+1)-1 ↔ c%(2*3^k)=b) := by
  let m := 3^(k+1)
  let P := 2*3^k
  have hm : 2≤m := by unfold m; rw [Nat.pow_succ]; have h : 0<3^k := Nat.pow_pos (by decide); omega
  have h3 : m%3=0 := by unfold m; rw [Nat.pow_succ,Nat.mul_mod]; simp
  obtain ⟨b,hb,e⟩ := unitReach k (m-1) w (by omega) hw
  change b<P at hb
  change (2^b*w)%m=(m-1)%m at e
  rw [Nat.mod_eq_of_lt (show m-1<m by omega)] at e
  have pp : 0<P := Nat.mul_pos (by decide) (Nat.pow_pos (by decide))
  have reduce (c : Nat) : (2^c*w)%m=(2^(c%P)*w)%m := by
    have decomp := Nat.mod_add_div c P
    have ep : 2^(P*(c/P))%m=1 := (orderExact k _).mpr ⟨c/P,rfl⟩
    conv => lhs; rw [← decomp,Nat.pow_add]
    rw [show 2^(c%P)*2^(P*(c/P))*w=2^(P*(c/P))*(2^(c%P)*w) by ac_rfl]
    rw [Nat.mul_mod,ep,Nat.one_mul,Nat.mod_mod]
  refine ⟨b,hb,?_⟩
  intro c
  change (2^c*w)%m=m-1 ↔ c%P=b
  rw [reduce c]
  constructor
  · intro h
    have q := Nat.mod_lt c pp
    by_cases l : b≤c%P
    · have d := twoLegal (k:=k) l e h
      obtain ⟨v,hv⟩ := d
      change c%P-b=P*v at hv
      by_cases v0 : v=0
      · simp [v0] at hv; omega
      · have hh := Nat.mul_le_mul_left P (show 1≤v by omega)
        omega
    · have d := twoLegal (k:=k) (show c%P≤b by omega) h e
      obtain ⟨v,hv⟩ := d
      change b-c%P=P*v at hv
      by_cases v0 : v=0
      · simp [v0] at hv; omega
      · have hh := Nat.mul_le_mul_left P (show 1≤v by omega)
        omega
  · intro h
    rw [h]
    exact e

end Dyadic

namespace OddBlock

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

theorem evenMake (k a : Nat) : EvenPath k (2^k*a) := by
  induction k generalizing a with
  | zero => trivial
  | succ k ih =>
    rw [Nat.pow_succ,Nat.mul_assoc]
    exact ⟨ih (2*a),by rw [halve]; omega⟩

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

theorem oddMake (k a : Nat) (ha : 0<a) :
    OddPath k (2^k*a-1) ∧ run k (2^k*a-1)=3^k*a-1 := by
  induction k generalizing a with
  | zero => simp [OddPath,run]
  | succ k ih =>
    rw [Nat.pow_succ,Nat.mul_assoc]
    obtain ⟨h,e⟩ := ih (2*a) (by omega)
    have v : 0<3^k*a := Nat.mul_pos (Nat.pow_pos (by decide)) ha
    have ef : 3^k*(2*a)-1=2*(3^k*a)-1 := by rw [show 3^k*(2*a)=2*(3^k*a) by ac_rfl]
    have odd : (3^k*(2*a)-1)%2=1 := by rw [ef]; omega
    refine ⟨⟨h,by rw [e]; exact odd⟩,?_⟩
    rw [run,e,Nat.pow_succ]
    unfold T
    split <;> rw [ef] at * <;> rw [show 3^k*3*a=3*(3^k*a) by ac_rfl] <;> omega

def History (a r b n w : Nat) : Prop :=
  EvenPath a n ∧ OddPath r (run a n) ∧ EvenPath b (run r (run a n)) ∧
    run b (run r (run a n))=w

theorem historyFormula {a r b n w : Nat} (h : History a r b n w) :
    3^r*(n+2^a)=2^(a+r)*(2^b*w+1) := by
  obtain ⟨he,ho,hf,hw⟩ := h
  have e := evenExact a n he
  have o := oddExact r (run a n) ho
  have f := evenExact b (run r (run a n)) hf
  rw [hw] at f
  rw [f] at o
  rw [Nat.pow_add,Nat.mul_assoc,o,show 2^a*(3^r*(run a n+1))=3^r*(2^a*(run a n+1)) by ac_rfl,
    Nat.mul_add (2^a),Nat.mul_one,← e]

theorem historyLegal {a r b n w : Nat} (h : History a r b n w) :
    3^r ∣ 2^b*w+1 := by
  have f := historyFormula h
  have cop : (3^r).Coprime (2^(a+r)) := Nat.Coprime.pow r (a+r) (by decide)
  exact cop.dvd_of_dvd_mul_left ⟨n+2^a,f.symm⟩

theorem historyExists {a r b w : Nat} (hr : 0<r)
    (h : 3^r ∣ 2^b*w+1) : ∃ n, 0<n ∧ History a r b n w := by
  obtain ⟨q,e⟩ := h
  have qp : 0<q := by
    by_cases h : q=0
    · rw [h,Nat.mul_zero] at e; omega
    · omega
  have p : 2≤2^r := Nat.pow_le_pow_right (show 0<2 by decide) (show 1≤r by omega)
  have z : 0<2^r*q-1 := by
    have h := Nat.mul_le_mul_right q p
    omega
  obtain ⟨o,ro⟩ := oddMake r q qp
  refine ⟨2^a*(2^r*q-1),Nat.mul_pos (Nat.pow_pos (by decide)) z,evenMake a _,?_⟩
  rw [halve]
  refine ⟨o,?_⟩
  rw [ro,show 3^r*q-1=2^b*w by omega]
  exact ⟨evenMake b _,halve b w⟩

theorem historyUnique {a r b n m w : Nat}
    (h : History a r b n w) (h' : History a r b m w) : n=m := by
  have f := historyFormula h
  have g := historyFormula h'
  have e : 3^r*(n+2^a)=3^r*(m+2^a) := f.trans g.symm
  have q := Nat.eq_of_mul_eq_mul_left (Nat.pow_pos (by decide)) e
  omega

theorem historyShift {r K b c n m w : Nat} (hr : 0<r) (hb : b≤K) (hc : c≤K)
    (h : History (K-b) r b n w) (h' : History (K-c) r c m w)
    (bc : b<c) : n<m := by
  have f := historyFormula h
  have g := historyFormula h'
  have e1 : 2^(K-b+r)*(2^b*w+1)=2^(K+r)*w+2^(K-b+r) := by
    rw [Nat.mul_add,Nat.mul_one,← Nat.mul_assoc,← Nat.pow_add,show K-b+r+b=K+r by omega]
  have e2 : 2^(K-c+r)*(2^c*w+1)=2^(K+r)*w+2^(K-c+r) := by
    rw [Nat.mul_add,Nat.mul_one,← Nat.mul_assoc,← Nat.pow_add,show K-c+r+c=K+r by omega]
  rw [e1,Nat.mul_add,Nat.pow_add 2 (K-b) r] at f
  rw [e2,Nat.mul_add,Nat.pow_add 2 (K-c) r] at g
  have p : 2^(K-c)<2^(K-b) := Nat.pow_lt_pow_right (by decide) (by omega)
  have q : 2^r<3^r := Nat.pow_lt_pow_left (by decide) (by omega)
  have pp : 0<3^r-2^r := by omega
  have z : (3^r-2^r)*2^(K-c)<(3^r-2^r)*2^(K-b) := Nat.mul_lt_mul_of_pos_left p pp
  rw [Nat.sub_mul,Nat.sub_mul] at z
  have z1 := Nat.mul_le_mul_right (2^(K-c)) (Nat.le_of_lt q)
  have z2 := Nat.mul_le_mul_right (2^(K-b)) (Nat.le_of_lt q)
  rw [Nat.mul_comm (2^(K-c)) (2^r)] at g
  rw [Nat.mul_comm (2^(K-b)) (2^r)] at f
  have mlt : 3^r*n<3^r*m := by omega
  exact Nat.lt_of_mul_lt_mul_left mlt

#print axioms historyLegal
#print axioms historyExists
#print axioms historyUnique
#print axioms historyShift

theorem legalMod (m u : Nat) (hm : 2≤m) :
    m ∣ u+1 ↔ u%m=m-1 := by
  rw [Nat.dvd_iff_mod_eq_zero,Nat.add_mod u 1,Nat.mod_eq_of_lt (show 1<m by omega)]
  have q := Nat.mod_lt u (show 0<m by omega)
  by_cases a : u%m+1<m
  · rw [Nat.mod_eq_of_lt a]
    omega
  · have e : u%m+1=m := by omega
    rw [e,Nat.mod_self]
    omega

theorem legalHistory (k K w : Nat) (hw : w%3≠0) :
    ∃ b0 : Nat, b0<2*3^k ∧ ∀ b,
      (∃ n, 0<n ∧ History (K-b) (k+1) b n w) ↔ b%(2*3^k)=b0 := by
  obtain ⟨b0,hb,eq⟩ := Dyadic.legalClass k w hw
  refine ⟨b0,hb,?_⟩
  intro b
  have h2 : 2≤3^(k+1) := by
    rw [Nat.pow_succ]
    have a : 0<3^k := Nat.pow_pos (by decide)
    omega
  constructor
  · rintro ⟨n,_,h⟩
    exact (eq b).mp ((legalMod _ _ h2).mp (historyLegal h))
  · intro h
    exact historyExists (by omega : 0<k+1) ((legalMod _ _ h2).mpr ((eq b).mpr h))

def count (K b0 P : Nat) := if b0≤K then (K-b0)/P+1 else 0

theorem clockCount {K b0 P : Nat} (hp : 0<P) (hb : b0<P) (b : Nat) :
    (b≤K ∧ b%P=b0) ↔ ∃ q, q<count K b0 P ∧ b=b0+P*q := by
  constructor
  · intro ⟨h,e⟩
    have decomp := Nat.mod_add_div b P
    rw [e] at decomp
    have le : b0≤K := by omega
    refine ⟨b/P,?_,decomp.symm⟩
    simp [count,le]
    have q : b/P≤(K-b0)/P := (Nat.le_div_iff_mul_le hp).mpr (by rw [Nat.mul_comm]; omega)
    omega
  · rintro ⟨q,h,e⟩
    by_cases l : b0≤K
    · simp [count,l] at h
      have z : q*P≤K-b0 := (Nat.le_div_iff_mul_le hp).mp (by omega : q≤(K-b0)/P)
      rw [Nat.mul_comm q P] at z
      refine ⟨by omega,?_⟩
      rw [e,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hb]
    · simp [count,l] at h

theorem exactCount (k K w : Nat) (hw : w%3≠0) :
    ∃ b0, b0<2*3^k ∧ ∀ b,
      (b≤K ∧ ∃ n, 0<n ∧ History (K-b) (k+1) b n w) ↔
      ∃ q, q<count K b0 (2*3^k) ∧ b=b0+(2*3^k)*q := by
  obtain ⟨b0,hb,h⟩ := legalHistory k K w hw
  refine ⟨b0,hb,?_⟩
  intro b
  rw [h b]
  exact clockCount (Nat.mul_pos (by decide) (Nat.pow_pos (by decide))) hb b

theorem noBlockDivThree {a r b n w : Nat} (hr : 0<r) (hw : w%3=0) :
    ¬ History a r b n w := by
  intro h
  have p : 3∣3^r := Nat.dvd_trans (show 3∣3^1 by decide) (Nat.pow_dvd_pow 3 (show 1≤r by omega))
  have q := Nat.dvd_trans p (historyLegal h)
  have z : 3∣2^b*w := Nat.dvd_mul_left_of_dvd (Nat.dvd_of_mod_eq_zero hw) _
  have e := Nat.dvd_sub q z
  rw [show 2^b*w+1-2^b*w=1 by omega] at e
  exact (by decide : ¬ 3∣1) e

#print axioms noBlockDivThree
#print axioms Dyadic.orderExact
#print axioms Dyadic.legalClass
#print axioms exactCount
end OddBlock
end CollatzAP
