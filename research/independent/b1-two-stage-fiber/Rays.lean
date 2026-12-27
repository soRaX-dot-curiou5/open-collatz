import Std

namespace Batch5Rays

def height (p : Nat) : Nat := if p = 3 ∨ p = 6 then 1 else 0

def step (z p : Nat) : Nat × Nat :=
  (if z % 2 = height p then (3 * z + z % 2) / 2 else (z + z % 2) / 2,
   (p + 1) % 7)

def run : Nat → Nat → Nat → Nat × Nat
  | 0, z, p => (z, p)
  | k + 1, z, p =>
    let next := step z p
    run k next.1 next.2

private theorem run_succ (k z p : Nat) :
    run (k + 1) z p = run k (step z p).1 (step z p).2 := rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem source_ray (v : Nat) :
    run 11 (6 * (28 + 1024 * v)) 1 = (183 + 6561 * v, 5) := by
  have hstart : 6 * (28 + 1024 * v) = 6144 * v + 168 := by omega
  rw [hstart]
  calc
    run 11 (6144 * v + 168) 1 = run 10 (9216 * v + 252) 2 := by
      rw [run_succ]
      have hs : step (6144 * v + 168) 1 = (9216 * v + 252, 2) := by
        simp [step, height, Nat.add_mod, Nat.mul_mod] <;> omega
      rw [hs]
    _ = run 9 (13824 * v + 378) 3 := by
      rw [run_succ]
      have hs : step (9216 * v + 252) 2 = (13824 * v + 378, 3) := by
        simp [step, height, Nat.add_mod, Nat.mul_mod] <;> omega
      rw [hs]
    _ = run 8 (6912 * v + 189) 4 := by
      rw [run_succ]
      have hs : step (13824 * v + 378) 3 = (6912 * v + 189, 4) := by
        simp [step, height, Nat.add_mod, Nat.mul_mod] <;> omega
      rw [hs]
    _ = run 7 (3456 * v + 95) 5 := by
      rw [run_succ]
      have hs : step (6912 * v + 189) 4 = (3456 * v + 95, 5) := by
        simp [step, height, Nat.add_mod, Nat.mul_mod] <;> omega
      rw [hs]
    _ = run 6 (1728 * v + 48) 6 := by
      rw [run_succ]
      have hs : step (3456 * v + 95) 5 = (1728 * v + 48, 6) := by
        simp [step, height, Nat.add_mod, Nat.mul_mod] <;> omega
      rw [hs]
    _ = run 5 (864 * v + 24) 0 := by
      rw [run_succ]
      have hs : step (1728 * v + 48) 6 = (864 * v + 24, 0) := by
        simp [step, height, Nat.add_mod, Nat.mul_mod] <;> omega
      rw [hs]
    _ = run 4 (1296 * v + 36) 1 := by
      rw [run_succ]
      have hs : step (864 * v + 24) 0 = (1296 * v + 36, 1) := by
        simp [step, height, Nat.add_mod, Nat.mul_mod] <;> omega
      rw [hs]
    _ = run 3 (1944 * v + 54) 2 := by
      rw [run_succ]
      have hs : step (1296 * v + 36) 1 = (1944 * v + 54, 2) := by
        simp [step, height, Nat.add_mod, Nat.mul_mod] <;> omega
      rw [hs]
    _ = run 2 (2916 * v + 81) 3 := by
      rw [run_succ]
      have hs : step (1944 * v + 54) 2 = (2916 * v + 81, 3) := by
        simp [step, height, Nat.add_mod, Nat.mul_mod] <;> omega
      rw [hs]
    _ = run 1 (4374 * v + 122) 4 := by
      rw [run_succ]
      have hs : step (2916 * v + 81) 3 = (4374 * v + 122, 4) := by
        simp [step, height, Nat.add_mod, Nat.mul_mod] <;> omega
      rw [hs]
    _ = run 0 (6561 * v + 183) 5 := by
      rw [run_succ]
      have hs : step (4374 * v + 122) 4 = (6561 * v + 183, 5) := by
        simp [step, height, Nat.add_mod, Nat.mul_mod] <;> omega
      rw [hs]
    _ = (183 + 6561 * v, 5) := by simp [run]; omega

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem middle_ray (v : Nat) :
    run 4 (6 * (18 + 648 * v)) 1 = (183 + 6561 * v, 5) := by
  have hstart : 6 * (18 + 648 * v) = 3888 * v + 108 := by omega
  rw [hstart]
  calc
    run 4 (3888 * v + 108) 1 = run 3 (5832 * v + 162) 2 := by
      rw [run_succ]
      have hs : step (3888 * v + 108) 1 = (5832 * v + 162, 2) := by
        simp [step, height, Nat.add_mod, Nat.mul_mod] <;> omega
      rw [hs]
    _ = run 2 (8748 * v + 243) 3 := by
      rw [run_succ]
      have hs : step (5832 * v + 162) 2 = (8748 * v + 243, 3) := by
        simp [step, height, Nat.add_mod, Nat.mul_mod] <;> omega
      rw [hs]
    _ = run 1 (13122 * v + 365) 4 := by
      rw [run_succ]
      have hs : step (8748 * v + 243) 3 = (13122 * v + 365, 4) := by
        simp [step, height, Nat.add_mod, Nat.mul_mod] <;> omega
      rw [hs]
    _ = run 0 (6561 * v + 183) 5 := by
      rw [run_succ]
      have hs : step (13122 * v + 365) 4 = (6561 * v + 183, 5) := by
        simp [step, height, Nat.add_mod, Nat.mul_mod] <;> omega
      rw [hs]
    _ = (183 + 6561 * v, 5) := by simp [run]; omega

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem target_ray (v : Nat) :
    run 4 (6 * (6 + 216 * v)) 1 = (183 + 6561 * v, 5) := by
  have hstart : 6 * (6 + 216 * v) = 1296 * v + 36 := by omega
  rw [hstart]
  calc
    run 4 (1296 * v + 36) 1 = run 3 (1944 * v + 54) 2 := by
      rw [run_succ]
      have hs : step (1296 * v + 36) 1 = (1944 * v + 54, 2) := by
        simp [step, height, Nat.add_mod, Nat.mul_mod] <;> omega
      rw [hs]
    _ = run 2 (2916 * v + 81) 3 := by
      rw [run_succ]
      have hs : step (1944 * v + 54) 2 = (2916 * v + 81, 3) := by
        simp [step, height, Nat.add_mod, Nat.mul_mod] <;> omega
      rw [hs]
    _ = run 1 (4374 * v + 122) 4 := by
      rw [run_succ]
      have hs : step (2916 * v + 81) 3 = (4374 * v + 122, 4) := by
        simp [step, height, Nat.add_mod, Nat.mul_mod] <;> omega
      rw [hs]
    _ = run 0 (6561 * v + 183) 5 := by
      rw [run_succ]
      have hs : step (4374 * v + 122) 4 = (6561 * v + 183, 5) := by
        simp [step, height, Nat.add_mod, Nat.mul_mod] <;> omega
      rw [hs]
    _ = (183 + 6561 * v, 5) := by simp [run]; omega

theorem composed_ray (v : Nat) :
    run 11 (6 * (28 + 1024 * v)) 1 = run 4 (6 * (6 + 216 * v)) 1 ∧
    0 < 6 + 216 * v ∧ 6 + 216 * v < 28 + 1024 * v := by
  constructor
  · rw [source_ray, target_ray]
  constructor <;> omega

theorem two_stage (v : Nat) :
    run 11 (6 * (28 + 1024 * v)) 1 = run 4 (6 * (18 + 648 * v)) 1 ∧
    run 4 (6 * (18 + 648 * v)) 1 = run 4 (6 * (6 + 216 * v)) 1 ∧
    0 < 6 + 216 * v ∧ 6 + 216 * v < 28 + 1024 * v := by
  constructor
  · rw [source_ray, middle_ray]
  constructor
  · rw [middle_ray, target_ray]
  constructor <;> omega

theorem missing_second_guard_counterexample :
    run 11 (6 * 8) 1 = run 4 (6 * 5) 1 ∧
    run 4 (6 * 5) 1 ≠ run 4 (6 * 1) 1 := by
  decide

theorem phase_guard_counterexample :
    (run 1 (6 * 2) 1).1 = (run 0 (6 * 3) 1).1 ∧
    (run 1 (6 * 2) 1).2 ≠ (run 0 (6 * 3) 1).2 := by
  decide

theorem rank_guard_counterexample :
    run 4 (6 * 5) 1 = run 11 (6 * 8) 1 ∧ 5 < 8 := by
  decide

#print axioms Batch5Rays.composed_ray
#print axioms Batch5Rays.two_stage
#print axioms Batch5Rays.missing_second_guard_counterexample
#print axioms Batch5Rays.phase_guard_counterexample
#print axioms Batch5Rays.rank_guard_counterexample

end Batch5Rays

