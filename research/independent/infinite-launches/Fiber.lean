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
def G (z : Nat) := 128*z-109
def rep : Nat → Nat → Nat
  | 0, z => z
  | n+1, z => G (rep n z)
theorem join (a b : Nat) (s : State) :
    run (a+b) s = run b (run a s) := by
  induction a generalizing s with
  | zero => simp [run]
  | succ n ih => rw [Nat.succ_add]; exact ih (step s)
theorem lap (v : Nat) :
    run 7 (128*v+19,2) = (1*v+1,2) := by
  have h0 : step (128*v+19,2) = (64*v+10,3) := by
    have e : (128*v+19)%2 = 1 := by omega
    simp [step, H, e] <;> omega
  have h1 : step (64*v+10,3) = (32*v+5,4) := by
    have e : (64*v+10)%2 = 0 := by omega
    simp [step, H, e] <;> omega
  have h2 : step (32*v+5,4) = (16*v+3,5) := by
    have e : (32*v+5)%2 = 1 := by omega
    simp [step, H, e] <;> omega
  have h3 : step (16*v+3,5) = (8*v+2,6) := by
    have e : (16*v+3)%2 = 1 := by omega
    simp [step, H, e] <;> omega
  have h4 : step (8*v+2,6) = (4*v+1,0) := by
    have e : (8*v+2)%2 = 0 := by omega
    simp [step, H, e] <;> omega
  have h5 : step (4*v+1,0) = (2*v+1,1) := by
    have e : (4*v+1)%2 = 1 := by omega
    simp [step, H, e] <;> omega
  have h6 : step (2*v+1,1) = (1*v+1,2) := by
    have e : (2*v+1)%2 = 1 := by omega
    simp [step, H, e] <;> omega
  rw [run, h0, run, h1, run, h2, run, h3, run, h4, run, h5, run, h6, run]
theorem back (z : Nat) (hz : z > 0) : run 7 (G z,2) = (z,2) := by
  have h := lap (z-1)
  rw [show 128*(z-1)+19 = G z by unfold G; omega, show 1*(z-1)+1=z by omega] at h
  exact h
theorem loops (n z : Nat) (hz : z>0) :
    rep n z ≥ z+n ∧ run (7*n) (rep n z,2) = (z,2) := by
  induction n with
  | zero => simp [rep,run]
  | succ n ih =>
    have h := ih.1
    constructor
    · rw [rep]; unfold G; omega
    · rw [rep, show 7*(n+1)=7+7*n by omega, join, back _ (by omega), ih.2]
theorem modSix (z : Nat) (hz : z>0) : rep 6 z % 9 = z % 9 := by
  simp [rep,G]
  omega
theorem divisible (r z : Nat) (hz : z>0) (h : z%9=0) :
    rep (6*r) z % 9=0 := by
  induction r with
  | zero => simpa [rep] using h
  | succ r ih =>
    have p := (loops (6*r) z hz).1
    rw [Nat.mul_succ]
    exact (modSix (rep (6*r) z) (by omega)).trans ih
theorem infiniteLaunches (z r : Nat) (hz : z>0) (h : z%9=0) :
    ∃ t : Nat, 9*t ≥ z+6*r ∧ run (42*r+1) (B t) = (z,2) := by
  obtain ⟨p,e⟩ := loops (6*r) z hz
  have d := divisible r z hz h
  let t := rep (6*r) z / 9
  have eq : 9*t = rep (6*r) z := by unfold t; omega
  refine ⟨t, by omega, ?_⟩
  have first : step (B t) = (9*t,2) := by
    have par : 6*t%2=0 := by omega
    simp [step,B,H,par] <;> omega
  rw [run,first,eq,show 42*r=7*(6*r) by omega,e]
#print axioms infiniteLaunches
end Fiber
