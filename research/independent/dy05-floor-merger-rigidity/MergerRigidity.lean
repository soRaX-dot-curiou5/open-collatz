import Std
namespace MergerRigidity

def T (n : Nat) := if n%2=0 then n/2 else (3*n+1)/2
def run : Nat → Nat → Nat
  | 0,n => n
  | k+1,n => T (run k n)
def odds : Nat → Nat → Nat
  | 0,_ => 0
  | k+1,n => odds k n + run k n%2

theorem stepExact (x : Nat) :
    2*T x = 3^(x%2)*x + x%2 := by
  have hp : x%2=0 ∨ x%2=1 := by omega
  rcases hp with h|h
  · simp [T,h]; omega
  · have hn : x%2≠0 := by omega
    simp [T,h]; omega

theorem oddsLe (k n : Nat) : odds k n≤k := by
  induction k with
  | zero => simp [odds]
  | succ k ih => rw [odds]; omega

theorem lower (k n : Nat) : 3^(odds k n)*n ≤ 2^k*run k n := by
  induction k with
  | zero => simp [odds,run]
  | succ k ih =>
    rw [odds,Nat.pow_add,run,Nat.pow_succ,Nat.mul_assoc (2^k) 2,stepExact]
    have h := Nat.mul_le_mul_left (3^(run k n%2)) ih
    calc
      _ ≤ 2^k*(3^(run k n%2)*run k n) := by
        simpa [Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] using h
      _ ≤ _ := Nat.mul_le_mul_left _ (Nat.le_add_right _ _)

theorem oddStepUpper (m g x : Nat) (hx : m≤x) :
    (3*m-(g+1))*(3*x+1) ≤ 3*((3*m-g)*x) := by
  by_cases hg : g≥3*m
  · have h : 3*m-(g+1)=0 := by omega
    simp [h]
  · let b := 3*m-(g+1)
    have ha : 3*m-g=b+1 := by dsimp [b]; omega
    have hb : b≤3*x := by dsimp [b]; omega
    change b*(3*x+1) ≤ 3*((3*m-g)*x)
    rw [ha]
    calc
      b*(3*x+1) = 3*(b*x)+b := by rw [Nat.mul_add]; simp [Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm]
      _ ≤ 3*(b*x)+3*x := Nat.add_le_add_left hb _
      _ = 3*((b+1)*x) := by rw [Nat.add_mul,Nat.mul_add]; simp

-- Exact rational correction estimate, written entirely in natural numbers.
theorem upper (m k n : Nat) (hf : ∀ j, j<k → m≤run j n) :
    (3*m-odds k n)*(2^k*run k n) ≤ 3*m*(3^(odds k n)*n) := by
  induction k with
  | zero => simp [run,odds]
  | succ k ih =>
    have hh := ih (fun j hj => hf j (by omega))
    have hx := hf k (by omega)
    let a := 3*m-odds k n
    let x := run k n
    let g := odds k n
    let p := 2^k
    change a*(p*x)≤3*m*(3^g*n) at hh
    rw [odds,run,Nat.pow_succ,Nat.mul_assoc (2^k) 2,stepExact]
    change (3*m-(g+x%2))*(p*(3^(x%2)*x+x%2))≤3*m*(3^(g+x%2)*n)
    have hpar : x%2=0 ∨ x%2=1 := by omega
    rcases hpar with hp|hp
    · simpa [hp,a] using hh
    · rw [hp,Nat.pow_succ 3 g,Nat.pow_one]
      calc
        _ = p*((3*m-(g+1))*(3*x+1)) := by ac_rfl
        _ ≤ p*(3*(a*x)) := Nat.mul_le_mul_left _ (oddStepUpper m g x hx)
        _ = 3*(a*(p*x)) := by ac_rfl
        _ ≤ 3*(3*m*(3^g*n)) := Nat.mul_le_mul_left _ hh
        _ = _ := by ac_rfl

-- Unequal-clock version; the reversed inequality follows by swapping paths.
theorem crossBound (m k l x y : Nat)
    (hy : ∀ j, j<l → m≤run j y)
    (he : run k x=run l y) :
    (3*m-odds l y)*(2^l*(3^(odds k x)*x)) ≤
      3*m*(2^k*(3^(odds l y)*y)) := by
  have h1 := lower k x
  rw [he] at h1
  have h2 := upper m l y hy
  calc
    _ ≤ (3*m-odds l y)*(2^l*(2^k*run l y)) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ h1)
    _ = 2^k*((3*m-odds l y)*(2^l*run l y)) := by ac_rfl
    _ ≤ 2^k*(3*m*(3^(odds l y)*y)) := Nat.mul_le_mul_left _ h2
    _ = _ := by ac_rfl

theorem mixedGapExact (m k x y : Nat)
    (hy : ∀ j, j<k → m≤run j y)
    (he : run k x=run k y)
    (hg : odds k y≤odds k x) :
    (3*m-odds k y)*(3^(odds k x-odds k y)*x) ≤ 3*m*y := by
  let gx := odds k x
  let gy := odds k y
  have h1 := lower k x
  rw [he] at h1
  have h2 := upper m k y hy
  have h3 := Nat.le_trans (Nat.mul_le_mul_left (3*m-gy) h1) h2
  change (3*m-gy)*(3^gx*x) ≤ 3*m*(3^gy*y) at h3
  have hpow : 3^gx=3^gy*3^(gx-gy) := by
    rw [← Nat.pow_add]
    congr 1
    omega
  rw [hpow] at h3
  have hh : 3^gy*((3*m-gy)*(3^(gx-gy)*x))≤3^gy*(3*m*y) := by
    simpa only [Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] using h3
  exact Nat.le_of_mul_le_mul_left hh (Nat.pow_pos (by decide))

theorem mixedGap (m k x y : Nat)
    (hm : 0<m) (hk : k≤m)
    (hy : ∀ j, j<k → m≤run j y)
    (he : run k x=run k y)
    (hg : odds k y<odds k x) :
    2*x≤y := by
  let gx := odds k x
  let gy := odds k y
  have hgy : gy≤m := Nat.le_trans (oddsLe k y) hk
  have hc : 2*m≤3*m-gy := by omega
  have hp : 3^gy*3 ≤ 3^gx := by
    rw [←Nat.pow_succ]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have h1 := lower k x
  change 3^gx*x ≤ 2^k*run k x at h1
  rw [he] at h1
  have h2 := upper m k y hy
  change (3*m-gy)*(2^k*run k y) ≤ 3*m*(3^gy*y) at h2
  have h3 : (3*m-gy)*(3^gx*x) ≤ 3*m*(3^gy*y) :=
    Nat.le_trans (Nat.mul_le_mul_left _ h1) h2
  have h4 : (2*m)*(3^gy*3*x) ≤ (3*m-gy)*(3^gx*x) :=
    Nat.mul_le_mul hc (Nat.mul_le_mul_right x hp)
  have h5 : (3*m*3^gy)*(2*x) ≤ (3*m*3^gy)*y := by
    simpa [Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] using Nat.le_trans h4 h3
  exact Nat.le_of_mul_le_mul_left h5 (Nat.mul_pos (by omega) (Nat.pow_pos (by decide)))

theorem equalOddCounts (m k x y : Nat)
    (hm : 0<m) (hk : k≤m) (hxy : x≤y) (hclose : y<2*x)
    (hx : ∀ j, j<k → m≤run j x)
    (hy : ∀ j, j<k → m≤run j y)
    (he : run k x=run k y) :
    odds k x=odds k y := by
  rcases Nat.lt_trichotomy (odds k x) (odds k y) with h|h|h
  · have hh := mixedGap m k y x hm hk hx he.symm h
    omega
  · exact h
  · have hh := mixedGap m k x y hm hk hy he h
    omega

#print axioms crossBound
#print axioms mixedGapExact
#print axioms upper
#print axioms mixedGap
#print axioms equalOddCounts
end MergerRigidity
