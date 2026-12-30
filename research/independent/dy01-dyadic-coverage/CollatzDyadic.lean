/- Constructive dyadic residue coverage in the positive shortcut Collatz map.
   Lean 4.24.0, Std only. -/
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

theorem affine (k r : Nat) :
    ∃ g : Nat, g≤k ∧ (0<g → run k r%3≠0) ∧
      ∀ i, run k (r+2^k*i)=run k r+3^g*i := by
  induction k with
  | zero => exact ⟨0,by simp,by simp,by simp [run]⟩
  | succ k ih =>
    obtain ⟨g,hg,hn,H⟩ := ih
    by_cases he : run k r%2=0
    · refine ⟨g,by omega,?_,?_⟩
      · intro hp
        have h := hn hp
        rw [run]
        simp [T,he]
        omega
      · intro i
        rw [run,run,show 2^(k+1)*i=2^k*(2*i) by rw [Nat.pow_succ]; ac_rfl,H,
          show 3^g*(2*i)=2*(3^g*i) by ac_rfl]
        unfold T
        split <;> omega
    · refine ⟨g+1,by omega,?_,?_⟩
      · intro _
        rw [run]; simp [T,he]; omega
      · intro i
        rw [run,run,show 2^(k+1)*i=2^k*(2*i) by rw [Nat.pow_succ]; ac_rfl,H,
          show 3^g*(2*i)=2*(3^g*i) by ac_rfl,Nat.pow_succ,Nat.mul_right_comm]
        unfold T
        split <;> omega

theorem powLarge (a : Nat) : a < 2^a := by
  induction a with
  | zero => decide
  | succ a ih => rw [Nat.pow_succ]; omega

theorem positiveUnit (w : Nat) (wp : 0<w) :
    ∃ j, 0<run j w ∧ run j w%3≠0 := by
  induction w using Nat.strongRecOn with
  | ind w ih =>
    by_cases h : w%3=0
    · by_cases even : w%2=0
      · have a : 0<T w := by simp [T,even]; omega
        have b : T w<w := by simp [T,even]; omega
        obtain ⟨j,hj,hu⟩ := ih (T w) b a
        exact ⟨1+j,by rw [plus]; exact hj,by rw [plus]; exact hu⟩
      · exact ⟨1,by change 0<T w; simp [T,even]; omega,
          by change T w%3≠0; simp [T,even]; omega⟩
    · exact ⟨0,wp,h⟩

theorem chooseLift {k r w : Nat} (wp : 0<w) (h : w%3≠0) :
    ∃ i t, t ≤ (run k r).log2+2*3^k ∧ run k (r+2^k*i)=2^t*w := by
  obtain ⟨g,hg,gu,H⟩ := affine k r
  let a := run k r
  let A := a.log2+1
  let W := 2^A*w
  have Wlarge : a ≤ W := by
    have q := Nat.mul_le_mul_left (2^A) (show 1≤w by omega)
    have z : a<2^A := Nat.lt_log2_self
    unfold W; omega
  have Wu : W%3≠0 := by
    unfold W
    rw [Nat.mul_mod]
    have h2 := powUnit A
    have h3 : 2^A%3=1 ∨ 2^A%3=2 := by omega
    have h4 : w%3=1 ∨ w%3=2 := by omega
    rcases h3 with h3|h3 <;> rcases h4 with h4|h4 <;> rw [h3,h4] <;> decide
  by_cases e : g=0
  · subst g
    refine ⟨W-a,A,by have p : 0<3^k := Nat.pow_pos (by decide); unfold A a; omega,?_⟩
    rw [H]; simp
    change a+(W-a)=W
    omega
  · obtain ⟨l,el⟩ := Nat.exists_eq_succ_of_ne_zero e
    obtain ⟨t,ht,eq⟩ := unitReach l a W (gu (by omega)) Wu
    have ww : a ≤ 2^t*W := by
      have q := Nat.mul_le_mul_right W (show 1≤2^t from Nat.pow_pos (by decide))
      omega
    have eq' : (2^t*W)%(3^g)=a%(3^g) := by rw [el]; exact eq
    have d : 3^g ∣ 2^t*W-a := by
      have h1 := Nat.mod_add_div (2^t*W) (3^g)
      have h2 := Nat.mod_add_div a (3^g)
      have h3 := Nat.div_le_div_right (c:=3^g) ww
      refine ⟨2^t*W/(3^g)-a/(3^g),?_⟩
      rw [Nat.mul_sub_left_distrib]
      omega
    obtain ⟨i,hi⟩ := d
    refine ⟨i,t+A,?_,?_⟩
    · have p := Nat.pow_le_pow_right (show 0<3 by decide) (show l≤k by omega)
      change t+(a.log2+1)≤a.log2+2*3^k
      omega
    · rw [H,Nat.pow_add,Nat.mul_assoc]
      change a+3^g*i=2^t*W
      omega

theorem arbitraryDyadic (seed k r B : Nat) (hp : 0<seed) :
    ∃ n j t : Nat, B<n ∧ n%2^k=r%2^k ∧ run k n=2^t*run j seed ∧
      t ≤ (run k (r+2^k*(B+1))).log2+2*3^k := by
  obtain ⟨j,jp,ju⟩ := positiveUnit seed hp
  let R := r+2^k*(B+1)
  obtain ⟨i,t,ht,e⟩ := chooseLift (k:=k) (r:=R) jp ju
  refine ⟨R+2^k*i,j,t,?_,?_,e,ht⟩
  · have pp : 1≤2^k := Nat.pow_pos (by decide)
    have q := Nat.mul_le_mul_right (B+1) pp
    unfold R
    omega
  · unfold R
    rw [Nat.add_mul_mod_self_left,Nat.add_mul_mod_self_left]

theorem componentDyadic (seed k r B : Nat) (hp : 0<seed) :
    ∃ n j t : Nat, B<n ∧ n%2^k=r%2^k ∧ run (k+t) n=run j seed := by
  obtain ⟨n,j,t,h,hr,e,_⟩ := arbitraryDyadic seed k r B hp
  exact ⟨n,j,t,h,hr,by rw [plus,e,halve]⟩

#print axioms unitReach
#print axioms arbitraryDyadic
#print axioms componentDyadic
end Dyadic
end CollatzAP
