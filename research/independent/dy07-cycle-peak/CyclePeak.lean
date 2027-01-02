import Std
namespace CyclePeak

def T (n : Nat) : Nat := if n%2=0 then n/2 else (3*n+1)/2
def run : Nat → Nat → Nat
  | 0,n => n
  | k+1,n => T (run k n)

theorem peakEven (M : Nat) (h : T M≤M) : M%2=0 := by
  by_cases he : M%2=0
  · exact he
  · simp [T,he] at h
    omega

theorem peakModEight (m M : Nat) (hsmall : M<4*m)
    (h1 : T M≤M) (h2 : m≤T (T M)) (h3 : T (T (T M))≤M) :
    M%8=2 := by
  have he := peakEven M h1
  have ho : (M/2)%2≠0 := by
    intro hh
    have hz : T (T M)=M/4 := by simp [T,he,hh]; omega
    rw [hz] at h2
    omega
  have hodd : (M/2)%4=1 ∨ (M/2)%4=3 := by omega
  rcases hodd with h|h
  · omega
  · have hp : ((3*(M/2)+1)/2)%2≠0 := by omega
    simp [T,he,ho,hp] at h3
    omega

theorem peakThird (M : Nat) (h : M%8=2) :
    T (T (T M))=(3*M+2)/8 := by
  have he : M%2=0 := by omega
  have ho : (M/2)%2≠0 := by omega
  have ht : ((3*(M/2)+1)/2)%2=0 := by omega
  simp [T,he,ho,ht]
  omega

theorem peakModThree (M z : Nat) (hM : 0<M) (hz : z≤M) (ht : T z=M) :
    M%3=2 := by
  by_cases he : z%2=0
  · simp [T,he] at ht
    omega
  · simp [T,he] at ht
    omega

-- Local estimate requiring only the peak and its next three iterates.
theorem aspectBound (m M : Nat) (h1 : T M≤M)
    (h2 : m≤T (T M)) (h3 : T (T (T M))≤M)
    (hl : m≤T (T (T M))) : 8*m≤3*M+2 := by
  by_cases hsmall : M<4*m
  · have h := peakModEight m M hsmall h1 h2 h3
    rw [peakThird M h] at hl
    omega
  · omega

theorem peakModSixteen (m M : Nat) (h8 : M%8=2) (hs : M<4*m)
    (h2 : T (T M)≤M) (h4 : m≤T (T (T (T M)))) : M%16=2 := by
  have he : M%2=0 := by omega
  have ho : (M/2)%2≠0 := by omega
  have ht : ((3*(M/2)+1)/2)%2=0 := by omega
  have hthird := peakThird M h8
  by_cases hh : M%16=2
  · exact hh
  · have hthirdEven : (T (T (T M)))%2=0 := by rw [hthird]; omega
    have hfour : T (T (T (T M)))=T (T M)/4 := by
      unfold T at hthirdEven ⊢
      simp [he,ho,ht] at hthirdEven ⊢
      split <;> omega
    rw [hfour] at h4
    omega

-- Periodic orbit starting at a maximum M, with all orbit values in [m,M].
theorem cyclePeak (m M p : Nat) (hm : 0<m) (hp : 0<p)
    (hperiod : run p M=M) (hbox : ∀ j, m≤run j M ∧ run j M≤M) :
    8*m≤3*M+2 ∧ (M<4*m → M%48=2) := by
  have h1 : T M≤M := (hbox 1).2
  have h2 : m≤T (T M) := (hbox 2).1
  have h3 : T (T (T M))≤M := (hbox 3).2
  have hl : m≤T (T (T M)) := (hbox 3).1
  constructor
  · exact aspectBound m M h1 h2 h3 hl
  · intro hs
    have h8 := peakModEight m M hs h1 h2 h3
    have h16 := peakModSixteen m M h8 hs (hbox 2).2 (hbox 4).1
    have hprev : T (run (p-1) M)=M := by
      have he : p-1+1=p := by omega
      change run (p-1+1) M=M
      rw [he,hperiod]
    have hz := (hbox (p-1)).2
    have hc := (hbox 0).1
    have h3' := peakModThree M (run (p-1) M) (Nat.lt_of_lt_of_le hm hc) hz hprev
    omega

#print axioms cyclePeak
#print axioms aspectBound
end CyclePeak
