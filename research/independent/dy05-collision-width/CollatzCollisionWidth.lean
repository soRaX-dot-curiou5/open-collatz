import Std
namespace CollisionWidth

def T (n : Nat) := if n%2=0 then n/2 else (3*n+1)/2

def run : Nat → Nat → Nat
| 0,n => n
| k+1,n => T (run k n)

def oddCount : Nat → Nat → Nat
| 0,_ => 0
| k+1,n => oddCount k n + run k n % 2

theorem countLe (k n : Nat) : oddCount k n ≤ k := by
  induction k with
  | zero => simp [oddCount]
  | succ k ih => rw [oddCount]; omega

/-- Affine correction is minimized by putting all odd ticks first,
    maximized by putting them last. Written without subtraction in the lower bound. -/
theorem envelope (k n : Nat) :
    3^(oddCount k n)*(n+1) ≤ 2^k*run k n+2^(oddCount k n) ∧
    2^k*run k n+2^k ≤ 3^(oddCount k n)*n+3^(oddCount k n)*2^(k-oddCount k n) := by
  induction k with
  | zero => simp [oddCount,run]
  | succ k ih =>
    let g := oddCount k n
    let z := run k n
    have gg : g≤k := countLe k n
    have p : 2^k=2^g*2^(k-g) := by rw [← Nat.pow_add]; congr 1; omega
    have q : 2^g ≤ 2^k := Nat.pow_le_pow_right (by decide) gg
    have c : 2^k ≤ 3^g*2^(k-g) := by
      rw [p]
      exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by decide) _)
    change 3^g*(n+1) ≤ 2^k*z+2^g ∧ 2^k*z+2^k ≤ 3^g*n+3^g*2^(k-g) at ih
    rcases ih with ⟨lo,hi⟩
    rw [run,oddCount]
    change 3^(g+z%2)*(n+1) ≤ 2^(k+1)*T z+2^(g+z%2) ∧
      2^(k+1)*T z+2^(k+1) ≤ 3^(g+z%2)*n+3^(g+z%2)*2^(k+1-(g+z%2))
    by_cases he : z%2=0
    · have steps : 2*(T z)=z := by simp [T,he]; omega
      rw [he,Nat.add_zero,show k+1-g=k-g+1 by omega,Nat.pow_succ 2 (k-g),Nat.pow_succ 2 k]
      have eq : 2^k*2*T z=2^k*z := by rw [Nat.mul_assoc,steps]
      rw [eq]
      constructor
      · exact lo
      · grind
    · have ho : z%2=1 := by omega
      have steps : 2*(T z)=3*z+1 := by simp [T,he]; omega
      rw [ho,show k+1-(g+1)=k-g by omega,Nat.pow_succ 3 g,Nat.pow_succ 2 k,Nat.pow_succ 2 g]
      have eq : 2^k*2*T z=3*(2^k*z)+2^k := by rw [Nat.mul_assoc,steps]; grind
      rw [eq]
      constructor
      · have h := Nat.mul_le_mul_left 3 lo
        grind
      · have h := Nat.mul_le_mul_left 3 hi
        grind

theorem mergerWidth {k x y : Nat} (hxy : x≤y)
    (hcount : oddCount k x=oddCount k y) (meet : run k x=run k y) :
    3^(oddCount k x)*(y-x) ≤
      (3^(oddCount k x)-2^(oddCount k x))*(2^(k-oddCount k x)-1) := by
  let g := oddCount k x
  have gg : g≤k := countLe k x
  have a := (envelope k x).2
  have b := (envelope k y).1
  rw [← hcount,← meet] at b
  change 3^g*(y+1) ≤ 2^k*run k x+2^g at b
  change 2^k*run k x+2^k ≤ 3^g*x+3^g*2^(k-g) at a
  have p : 2^k=2^g*2^(k-g) := by rw [← Nat.pow_add]; congr 1; omega
  have q : 2^g≤3^g := Nat.pow_le_pow_left (by decide) _
  have r : 1≤2^(k-g) := Nat.pow_pos (by decide)
  have eq : (3^g-2^g)*(2^(k-g)-1) + 3^g + 2^k =
      3^g*2^(k-g)+2^g := by
    have hA : 3^g-2^g+2^g=3^g := Nat.sub_add_cancel q
    have hD : 2^(k-g)-1+1=2^(k-g) := Nat.sub_add_cancel r
    rw [p]
    grind
  change 3^g*(y-x) ≤ (3^g-2^g)*(2^(k-g)-1)
  have hmul := Nat.mul_le_mul_left (3^g) hxy
  rw [Nat.mul_sub_left_distrib]
  rw [Nat.mul_add,Nat.mul_one] at b
  omega

theorem noWideMerger {k x y : Nat} (hxy : x<y)
    (hcount : oddCount k x=oddCount k y)
    (wide : 2^(k-oddCount k x) ≤ y-x+1) :
    run k x≠run k y := by
  intro meet
  have h := mergerWidth (Nat.le_of_lt hxy) hcount meet
  let A := 3^(oddCount k x)
  let B := 2^(oddCount k x)
  let D := 2^(k-oddCount k x)
  have b : 0<B := Nat.pow_pos (by decide)
  have c : B≤A := Nat.pow_le_pow_left (by decide) _
  have d : D-1≤y-x := by omega
  have h1 := Nat.mul_le_mul_left (A-B) d
  have h2 : (A-B)*(y-x)+B*(y-x)=A*(y-x) := by rw [Nat.sub_mul]; have := Nat.mul_le_mul_right (y-x) c; omega
  have h3 : 0<B*(y-x) := Nat.mul_pos b (by omega)
  change A*(y-x)≤(A-B)*(D-1) at h
  omega

#print axioms envelope
#print axioms mergerWidth
#print axioms noWideMerger

theorem run_add (k p n : Nat) : run (p+k) n=run k (run p n) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [← Nat.add_assoc,run,ih,run]

theorem count_add (k p n : Nat) :
    oddCount (p+k) n=oddCount p n+oddCount k (run p n) := by
  induction k with
  | zero => simp [oddCount]
  | succ k ih =>
    rw [← Nat.add_assoc,oddCount,oddCount,ih,run_add,Nat.add_assoc]

theorem allOddFormula {p n : Nat} (h : oddCount p n=p) :
    2^p*(run p n+1)=3^p*(n+1) := by
  induction p with
  | zero => simp [run]
  | succ p ih =>
    have hp := countLe p n
    rw [oddCount] at h
    have h1 : oddCount p n=p := by omega
    have h2 : run p n%2≠0 := by omega
    have f : 2*(T (run p n)+1)=3*(run p n+1) := by simp [T,h2]; omega
    rw [Nat.pow_succ,Nat.pow_succ,run,Nat.mul_assoc,f]
    calc
      _ = 3*(2^p*(run p n+1)) := by ac_rfl
      _ = _ := by rw [ih h1]; ac_rfl

/-- A common initial odd segment reduces the possible same-clock merger
    width; this applies in particular to two full minima (p = 2). -/
theorem prefixWidth {p k x y : Nat} (xy : x≤y)
    (hx : oddCount p x=p) (hy : oddCount p y=p)
    (hc : oddCount (p+k) x=oddCount (p+k) y)
    (hm : run (p+k) x=run (p+k) y) :
    3^(p+oddCount k (run p x))*(y-x) ≤
      2^p*((3^(oddCount k (run p x))-2^(oddCount k (run p x))) *
      (2^(k-oddCount k (run p x))-1)) := by
  let a := run p x
  let b := run p y
  let C := 2^p
  let D := 3^p
  have f : C*(a+1)=D*(x+1) := allOddFormula hx
  have g : C*(b+1)=D*(y+1) := allOddFormula hy
  have h : C*(a+1)≤C*(b+1) := by
    rw [f,g]
    exact Nat.mul_le_mul_left _ (by omega)
  have ab : a≤b := by
    have := Nat.le_of_mul_le_mul_left h (show 0<C from Nat.pow_pos (by decide))
    omega
  have diff : C*(b-a)=D*(y-x) := by
    rw [Nat.mul_sub_left_distrib,Nat.mul_sub_left_distrib]
    simp only [Nat.mul_add,Nat.mul_one] at f g
    omega
  rw [count_add,count_add,hx,hy] at hc
  rw [run_add,run_add] at hm
  have hc' : oddCount k a=oddCount k b := by
    change p+oddCount k a=p+oddCount k b at hc
    omega
  have q := mergerWidth ab hc' hm
  have z := Nat.mul_le_mul_left C q
  change 3^(p+oddCount k a)*(y-x) ≤ _
  rw [Nat.pow_add]
  change D*3^(oddCount k a)*(y-x) ≤ _
  calc
    _ = 3^(oddCount k a)*(D*(y-x)) := by ac_rfl
    _ = 3^(oddCount k a)*(C*(b-a)) := by rw [diff]
    _ = C*(3^(oddCount k a)*(b-a)) := by ac_rfl
    _ ≤ _ := z

#print axioms prefixWidth

theorem evenBlock (e n : Nat) :
    run e (2^e*n)=n ∧ oddCount e (2^e*n)=0 := by
  induction e generalizing n with
  | zero => simp [run,oddCount]
  | succ e ih =>
    rw [Nat.pow_succ,Nat.mul_assoc,run,oddCount,(ih (2*n)).1,(ih (2*n)).2]
    simp [T]

theorem oddBlock (g a : Nat) (ha : 0<a) :
    run g (2^g*a-1)=3^g*a-1 ∧ oddCount g (2^g*a-1)=g := by
  induction g generalizing a with
  | zero => simp [run,oddCount]
  | succ g ih =>
    have pp : 0<2^g*a := Nat.mul_pos (Nat.pow_pos (by decide)) ha
    have f : T (2^(g+1)*a-1)=2^g*(3*a)-1 := by
      rw [Nat.pow_succ,show 2^g*2*a=2*(2^g*a) by ac_rfl,
        show 2^g*(3*a)=3*(2^g*a) by ac_rfl]
      unfold T
      split <;> omega
    have parity : (2^(g+1)*a-1)%2=1 := by
      rw [Nat.pow_succ,show 2^g*2*a=2*(2^g*a) by ac_rfl]
      omega
    constructor
    · calc
        run (g+1) (2^(g+1)*a-1) = run (1+g) (2^(g+1)*a-1) := by rw [Nat.add_comm 1 g]
        _ = run g (T (2^(g+1)*a-1)) := by rw [run_add]; rfl
        _ = 3^(g+1)*a-1 := by rw [f,(ih (3*a) (by omega)).1,Nat.pow_succ]; ac_rfl
    · calc
        oddCount (g+1) (2^(g+1)*a-1) = oddCount (1+g) (2^(g+1)*a-1) := by rw [Nat.add_comm 1 g]
        _ = (2^(g+1)*a-1)%2 + oddCount g (T (2^(g+1)*a-1)) := by rw [count_add]; simp [oddCount,run]
        _ = g+1 := by rw [parity,f,(ih (3*a) (by omega)).2]; omega

theorem deltaAlg {A C d a u v h : Nat}
    (hu : u+1=A*a) (hv : v+1=C*a) (hh : h+A=C) :
    (1+C*d)*u+d*h+1=A*(a+d*v) := by
  grind

theorem endpointAlg {C d a v : Nat} (hv : v+1=C*a) :
    C*(a+d*v)=(1+C*d)*v+1 := by grind

theorem attainable {g e a : Nat} (ga : 0<g) (ea : 0<e) (ha : 0<a)
    (div : 3^g ∣ 2^e-1) :
    ∃ x y, 0<x ∧ x<y ∧
      oddCount (e+g) x=g ∧ oddCount (e+g) y=g ∧ run (e+g) x=run (e+g) y ∧
      3^g*(y-x)=(3^g-2^g)*(2^e-1) := by
  obtain ⟨d,hd⟩ := div
  let A := 2^g
  let C := 3^g
  let D := 2^e
  have ap : 1<A := by
    have h := Nat.pow_le_pow_right (show 0<2 by decide) (show 1≤g by omega)
    exact h
  have ca : A<C := by
    have h := Nat.pow_lt_pow_left (show 2<3 by decide) (by omega : g≠0)
    exact h
  have dp : 1<D := by
    have h := Nat.pow_le_pow_right (show 0<2 by decide) (show 1≤e by omega)
    exact h
  change D-1=C*d at hd
  have de : D=1+C*d := by omega
  have dpos : 0<d := by by_cases h : d=0 <;> simp_all <;> omega
  let b := a+d*(C*a-1)
  have bp : 0<b := by unfold b; omega
  let x := D*(A*a-1)
  let y := A*b-1
  have aa : 1<A*a := by
    have h := Nat.mul_le_mul_left A (show 1≤a by omega)
    simp at h
    omega
  have cc : 1<C*a := by
    have h := Nat.mul_le_mul_left C (show 1≤a by omega)
    simp at h
    omega
  have bb : 0<A*b := Nat.mul_pos (by omega) bp
  have cb : 0<C*b := Nat.mul_pos (by omega) bp
  have xx : 0<x := Nat.mul_pos (by omega) (by omega)
  have delta : x+d*(C-A)=y := by
    have h1 : A*a-1+1=A*a := by omega
    have h2 : C*a-1+1=C*a := by omega
    have h3 : C-A+A=C := Nat.sub_add_cancel (by omega)
    have h := deltaAlg (d:=d) h1 h2 h3
    rw [← de] at h
    change x+d*(C-A)+1=A*b at h
    change x+d*(C-A)=A*b-1
    omega
  have yy : x<y := by
    have hp := Nat.mul_pos dpos (show 0<C-A by omega)
    omega
  have endpoint : C*b-1=D*(C*a-1) := by
    have h2 : C*a-1+1=C*a := by omega
    have h := endpointAlg (d:=d) h2
    rw [← de] at h
    change C*b=D*(C*a-1)+1 at h
    omega
  have ox := oddBlock g a ha
  have oy := oddBlock g b bp
  have ex := evenBlock e (A*a-1)
  have ey := evenBlock e (C*a-1)
  refine ⟨x,y,xx,yy,?_,?_,?_,?_⟩
  · change oddCount (e+g) (2^e*(2^g*a-1))=g
    rw [count_add,ex.1,ex.2,ox.2]; simp
  · rw [Nat.add_comm e g,count_add]
    change oddCount g (2^g*b-1)+oddCount e (run g (2^g*b-1))=g
    rw [oy.1,oy.2]
    change g+oddCount e (C*b-1)=g
    rw [endpoint,ey.2]; simp
  · rw [run_add,Nat.add_comm e g,run_add]
    change run g (run e (2^e*(2^g*a-1)))=run e (run g (2^g*b-1))
    rw [ex.1,ox.1,oy.1]
    change C*a-1=run e (C*b-1)
    rw [endpoint,ey.1]
  · change C*(y-x)=(C-A)*(D-1)
    rw [show y-x=d*(C-A) by omega,hd]
    ac_rfl

#print axioms attainable
end CollisionWidth
