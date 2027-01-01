import Std
namespace PhasePacking

def T (n : Nat) : Nat := if n % 2 = 0 then n / 2 else (3*n+1)/2
def run : Nat → Nat → Nat
  | 0, n => n
  | k+1, n => T (run k n)
def odds : Nat → Nat → Nat
  | 0, _ => 0
  | k+1, n => odds k n + (run k n % 2)

theorem affineBound (k n : Nat) :
    2^k * (run k n + 1) ≤ 3^(odds k n) * (n + 2^k) := by
  induction k with
  | zero => simp [run, odds]
  | succ k ih =>
    let x := run k n
    let g := odds k n
    let p := 2^k
    let a := 3^g
    change p*(x+1) ≤ a*(n+p) at ih
    rw [run, odds, Nat.pow_succ]
    change (p*2)*(T x+1) ≤ 3^(g+x%2)*(n+p*2)
    by_cases h : x%2=0
    · have hx : 2*(T x+1)=x+2 := by simp [T,h]; omega
      rw [h, Nat.add_zero, Nat.mul_assoc, hx]
      change p*(x+2) ≤ a*(n+p*2)
      have hh : p*x+p ≤ a*n+a*p := by
        simpa [Nat.mul_add] using ih
      have ha : 1≤a := by dsimp [a]; exact Nat.one_le_pow _ _ (by decide)
      have hp : p≤a*p := by
        simpa using Nat.mul_le_mul_right p ha
      calc
        p*(x+2) = p*(x+1)+p := by simp [Nat.mul_succ]
        _ ≤ a*(n+p)+a*p := Nat.add_le_add ih hp
        _ = a*(n+p*2) := by rw [← Nat.mul_add]; congr 1; omega
    · have hm : x%2=1 := by omega
      have hx : 2*(T x+1)=3*(x+1) := by simp [T,h]; omega
      rw [hm, Nat.pow_succ, Nat.mul_assoc, hx]
      change p*(3*(x+1)) ≤ (a*3)*(n+p*2)
      have hc : a*(n+p) ≤ a*(n+p*2) := Nat.mul_le_mul_left _ (by omega)
      have hh := Nat.mul_le_mul_left 3 (Nat.le_trans ih hc)
      simpa [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm] using hh

theorem heightBound (k n : Nat) (hn : n ≤ 2^k) :
    run k n+1 ≤ 2*3^(odds k n) := by
  have h := affineBound k n
  have h2 : 3^(odds k n)*(n+2^k) ≤ 3^(odds k n)*(2^k+2^k) :=
    Nat.mul_le_mul_left _ (by omega)
  have h3 : 2^k*(run k n+1) ≤ 2^k*(2*3^(odds k n)) := by
    simpa [← Nat.two_mul, Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm] using Nat.le_trans h h2
  exact Nat.le_of_mul_le_mul_left h3 (Nat.two_pow_pos _)

def word : Nat → Nat → List Bool
  | 0, _ => []
  | k+1, n => (n%2==1) :: word k (T n)

theorem parityInject (k n m : Nat) (h : n≤m) (hw : word k n=word k m) :
    2^k ∣ m-n := by
  induction k generalizing n m with
  | zero => simp
  | succ k ih =>
    simp only [word, List.cons.injEq] at hw
    obtain ⟨hb, ht⟩ := hw
    have hp : n%2=m%2 := by
      have hn : n%2=0 ∨ n%2=1 := by omega
      have hm : m%2=0 ∨ m%2=1 := by omega
      rcases hn with hn|hn <;> rcases hm with hm|hm
      · omega
      · simp [hn,hm] at hb
      · simp [hn,hm] at hb
      · omega
    by_cases hn : n%2=0
    · have hm : m%2=0 := by omega
      have hT : T n ≤ T m := by simp [T, hn, hm]; omega
      have hd := ih _ _ hT ht
      obtain ⟨c,hc⟩ := hd
      have he : m-n = 2*(T m-T n) := by simp [T, hn, hm]; omega
      rw [he,hc,Nat.pow_succ]
      exact ⟨c,by ac_rfl⟩
    · have hm : m%2≠0 := by omega
      have hT : T n ≤ T m := by simp [T, hn, hm]; omega
      have hd := ih _ _ hT ht
      obtain ⟨c,hc⟩ := hd
      have he : 3*(m-n) = 2*(T m-T n) := by simp [T, hn, hm]; omega
      have hz : 2^(k+1) ∣ 3*(m-n) := by
        rw [he,hc,Nat.pow_succ]
        exact ⟨c,by ac_rfl⟩
      have cop : Nat.Coprime (2^(k+1)) 3 := by
        simpa using Nat.Coprime.pow (k+1) 1 (by decide : Nat.Coprime 2 3)
      exact cop.dvd_of_dvd_mul_left hz

theorem wordUnique (k n m : Nat) (hn : 0<n) (hm : m≤2^k)
    (h : n≤m) (hw : word k n=word k m) : n=m := by
  have hd := parityInject k n m h hw
  by_cases hne : n=m
  · exact hne
  · have hpos : 0<m-n := by omega
    have hz := Nat.le_of_dvd hpos hd
    omega

-- Number of length-k binary words with at least t ones.
def hi : Nat → Nat → Nat
  | 0, 0 => 1
  | 0, _+1 => 0
  | k+1, 0 => 2^(k+1)
  | k+1, t+1 => hi k (t+1) + hi k t

def ones : List Bool → Nat
  | [] => 0
  | b::bs => (if b then 1 else 0) + ones bs

def words : Nat → List (List Bool)
  | 0 => [[]]
  | k+1 => (words k).map (false::·) ++ (words k).map (true::·)

theorem wordMem (k n : Nat) : word k n ∈ words k := by
  induction k generalizing n with
  | zero => simp [word,words]
  | succ k ih =>
    simp only [word, words, List.mem_append, List.mem_map]
    cases h : (n%2==1)
    · left; exact ⟨word k (T n),ih _,rfl⟩
    · right; exact ⟨word k (T n),ih _,rfl⟩

theorem runFirst (k n : Nat) : run (k+1) n = run k (T n) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [run,ih,run]

theorem oddsFirst (k n : Nat) : odds (k+1) n = n%2+odds k (T n) := by
  induction k with
  | zero => simp [odds, run]
  | succ k ih => rw [odds,ih,runFirst,odds]; omega

theorem wordOnes (k n : Nat) : ones (word k n)=odds k n := by
  induction k generalizing n with
  | zero => rfl
  | succ k ih =>
    rw [word,ones,ih,oddsFirst]
    have h : n%2=0 ∨ n%2=1 := by omega
    rcases h with h|h <;> simp [h]

theorem wordsLength (k : Nat) : (words k).length=2^k := by
  induction k with
  | zero => rfl
  | succ k ih => simp [words,ih,Nat.pow_succ]; omega

theorem hiExact (k t : Nat) :
    (words k).countP (fun w => decide (t≤ones w)) = hi k t := by
  induction k generalizing t with
  | zero => cases t <;> simp [words,ones,hi]
  | succ k ih =>
    cases t with
    | zero => simp [hi,wordsLength,List.countP_true]
    | succ t =>
      rw [words, List.countP_append, List.countP_map, List.countP_map, hi]
      have h0 : ((fun w => decide (t+1≤ones w)) ∘ (false::·)) =
          (fun w => decide (t+1≤ones w)) := by funext w; simp [ones]
      have h1 : ((fun w => decide (t+1≤ones w)) ∘ (true::·)) =
          (fun w => decide (t≤ones w)) := by
        funext w
        simp [ones]; omega
      rw [h0,h1,ih,ih]

theorem hiBound (k t : Nat) : 2^t * hi k t ≤ 3^k := by
  induction k generalizing t with
  | zero => cases t <;> simp [hi]
  | succ k ih =>
    cases t with
    | zero =>
      simp [hi]
      exact Nat.pow_le_pow_left (by decide : 2≤3) _
    | succ t =>
      have h1 := ih (t+1)
      have h2 := Nat.mul_le_mul_left 2 (ih t)
      rw [hi, Nat.mul_add, Nat.pow_succ 3]
      have he : 2^(t+1)*hi k t = 2*(2^t*hi k t) := by
        rw [Nat.pow_succ]; ac_rfl
      rw [he]
      omega

theorem lowDescent (m n : Nat) (hn : n≤2^(8*(m+1)))
    (h : odds (8*(m+1)) n < 5*m) :
    run (8*(m+1)) n < 256^m := by
  have h1 := heightBound _ _ hn
  have he : odds (8*(m+1)) n+1≤5*m := by omega
  have hp := Nat.pow_le_pow_right (by decide : 0<3) he
  rw [Nat.pow_succ, Nat.pow_mul] at hp
  have hp2 : 243^m≤256^m := Nat.pow_le_pow_left (by decide) _
  have hz := Nat.le_trans hp hp2
  omega

theorem highBound (m : Nat) :
    hi (8*(m+1)) (5*m) ≤ 6561*206^m := by
  have h := hiBound (8*(m+1)) (5*m)
  rw [Nat.pow_mul, Nat.pow_mul, Nat.pow_succ] at h
  change 32^m * hi (8*(m+1)) (5*m) ≤ 6561^m*6561 at h
  have hp : 6561^m ≤ (32*206)^m := Nat.pow_le_pow_left (by decide) _
  have h2 := Nat.mul_le_mul_right 6561 hp
  rw [Nat.mul_pow] at h2
  have h3 := Nat.le_trans h h2
  have h4 : 32^m*hi (8*(m+1)) (5*m) ≤ 32^m*(6561*206^m) := by
    simpa [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm] using h3
  exact Nat.le_of_mul_le_mul_left h4 (Nat.pow_pos (by decide))

theorem packingRecurrence (F : Nat → Nat) (h0 : F 0 ≤ 1)
    (hs : ∀ m, F (m+1) ≤ F m + 6561*206^m) :
    ∀ m, F m ≤ 33*206^m := by
  intro m
  induction m with
  | zero => simp; omega
  | succ m ih =>
    have hm := hs m
    rw [Nat.pow_succ]
    omega

theorem nodupBound {α : Type} [BEq α] [LawfulBEq α] (L M : List α)
    (h : L.Nodup) (hs : ∀ x, x∈L → x∈M) : L.length≤M.length := by
  induction L generalizing M with
  | nil => simp
  | cons a l ih =>
    rw [List.nodup_cons] at h
    have ha : a∈M := hs a (by simp)
    have ht : ∀ x, x∈l → x∈M.erase a := by
      intro x hx
      have hn : x≠a := by intro e; subst x; exact h.1 hx
      exact (List.mem_erase_of_ne hn).2 (hs x (by simp [hx]))
    have hh := ih (M.erase a) h.2 ht
    rw [List.length_erase_of_mem ha] at hh
    have hp : 0<M.length := List.length_pos_of_mem ha
    simp; omega

theorem runAdd (k j n : Nat) : run (k+j) n = run j (run k n) := by
  induction j with
  | zero => rfl
  | succ j ih => rw [Nat.add_succ,run,ih,run]

theorem runPos (k n : Nat) (hn : 0<n) : 0<run k n := by
  induction k with
  | zero => exact hn
  | succ k ih =>
    rw [run]
    unfold T
    split <;> omega

def separated (L : List Nat) : Prop :=
  L.Pairwise (fun a b => ∀ j, run j a ≠ run j b)

theorem sepNodup (L : List Nat) (h : separated L) : L.Nodup :=
  List.nodup_iff_pairwise_ne.mpr (h.imp (fun h => h 0))

theorem wordsNodup (k : Nat) (L : List Nat) (hs : L.Nodup)
    (hb : ∀ n, n∈L → 0<n ∧ n≤2^k) : (L.map (word k)).Nodup := by
  induction L with
  | nil => simp
  | cons a l ih =>
    rw [List.nodup_cons] at hs
    simp only [List.map_cons,List.nodup_cons]
    constructor
    · intro h
      obtain ⟨b,hb',he⟩ := List.mem_map.mp h
      have ba := hb a (by simp)
      have bb := hb b (by simp [hb'])
      have e : a=b := by
        by_cases hle : a≤b
        · exact wordUnique k a b ba.1 bb.2 hle he.symm
        · exact (wordUnique k b a bb.1 ba.2 (by omega) he).symm
      exact hs.1 (e ▸ hb')
    · apply ih hs.2
      intro n hn
      exact hb n (by simp [hn])

theorem filterSplit (p : Nat → Bool) (L : List Nat) :
    (L.filter p).length+(L.filter (fun n => !p n)).length=L.length := by
  induction L with
  | nil => rfl
  | cons a l ih =>
    cases h : p a <;> simp [h] <;> omega

theorem phasePacking (m : Nat) (L : List Nat) (hs : separated L)
    (hb : ∀ n, n∈L → 0<n ∧ n≤256^m) : L.length≤33*206^m := by
  induction m generalizing L with
  | zero =>
    have h : L.length≤([1] : List Nat).length := nodupBound L [1] (sepNodup _ hs) (by
      intro n hn
      have hh := hb n hn
      simp at hh ⊢
      omega)
    simp at h ⊢; omega
  | succ m ih =>
    let k := 8*(m+1)
    let p := fun n => decide (odds k n<5*m)
    let A := L.filter p
    let B := L.filter (fun n => !p n)
    have ha : ∀ n, n∈A → 0<n ∧ n≤2^k ∧ odds k n<5*m := by
      intro n hn
      have hh := List.mem_filter.mp hn
      have h := hb n hh.1
      have he : 2^k=256^(m+1) := by dsimp [k]; rw [Nat.pow_mul]
      exact ⟨h.1,he ▸ h.2,of_decide_eq_true hh.2⟩
    have hsA : separated (A.map (run k)) := by
      apply List.pairwise_map.mpr
      apply (hs.filter p).imp
      intro a b h j he
      exact h (k+j) (by rw [runAdd,runAdd,he])
    have hl : A.length ≤ 33*206^m := by
      have h := ih (A.map (run k)) hsA (by
        intro n hn
        obtain ⟨a,haa,rfl⟩ := List.mem_map.mp hn
        have h := ha a haa
        exact ⟨runPos k a h.1,Nat.le_of_lt (lowDescent m a h.2.1 h.2.2)⟩)
      simpa using h
    have hb' : ∀ n, n∈B → 0<n ∧ n≤2^k ∧ 5*m≤odds k n := by
      intro n hn
      have hh := List.mem_filter.mp hn
      have h := hb n hh.1
      have he : 2^k=256^(m+1) := by dsimp [k]; rw [Nat.pow_mul]
      have hh' : ¬ odds k n<5*m := by simpa [p] using hh.2
      exact ⟨h.1,he ▸ h.2,by omega⟩
    have hBn := wordsNodup k B (sepNodup B (hs.filter _)) (by
      intro n hn
      exact ⟨(hb' n hn).1,(hb' n hn).2.1⟩)
    have hh := nodupBound (B.map (word k)) ((words k).filter (fun w => decide (5*m≤ones w))) hBn (by
      intro w hw
      obtain ⟨n,hn,rfl⟩ := List.mem_map.mp hw
      exact List.mem_filter.mpr ⟨wordMem k n,by simp [wordOnes,(hb' n hn).2.2]⟩)
    rw [← List.countP_eq_length_filter,hiExact,List.length_map] at hh
    have hB : B.length≤6561*206^m := Nat.le_trans hh (highBound m)
    have hsum : A.length+B.length=L.length := filterSplit p L
    rw [Nat.pow_succ]
    omega

#print axioms phasePacking
#print axioms wordUnique
#print axioms wordMem
#print axioms wordOnes
#print axioms hiExact
#print axioms heightBound
#print axioms hiBound
#print axioms lowDescent
#print axioms highBound
#print axioms packingRecurrence
end PhasePacking
