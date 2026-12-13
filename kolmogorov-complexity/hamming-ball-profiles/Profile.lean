import Std

/- The profile in multiplicative coordinates. V is the ball volume,
   N the size of the cube. We prove the profile bounds for any Volume
   structure and instantiate Volume unconditionally for Hamming balls. -/
namespace Q20

structure Volume (V : Nat → Nat) (N : Nat) : Prop where
  one : V 0 = 1
  mono : ∀ {a b}, a ≤ b → V a ≤ V b
  bound : ∀ a, V a ≤ N
  pos : ∀ a, 0 < V a
  shift : ∀ {a c}, c ≤ a → ∀ b, V (a+b) * V c ≤ V a * V (c+b)

variable {V : Nat → Nat} {N : Nat}

def raw (V : Nat → Nat) (s r : Nat) :=
  if r ≤ s then V (s+r)
  else if r ≤ 2*s then V (2*s) * V (r-s)
  else V s * V r

def W (V : Nat → Nat) (N s r : Nat) := min N (raw V s r)

theorem submul (h : Volume V N) (a b : Nat) : V (a+b) ≤ V a * V b := by
  simpa [h.one] using h.shift (Nat.zero_le a) b

theorem upperRaw (h : Volume V N) (s r t : Nat) (hr : r ≤ t) :
    raw V s t ≤ raw V s r * V (t-r) := by
  unfold raw
  split <;> split
  · simpa [show s+r+(t-r) = s+t by omega] using submul h (s+r) (t-r)
  · omega
  · rename_i ht ht2
    split
    · have e := h.shift (a := s+r) (c := t-s) (by omega) (s-r)
      rwa [show s+r+(s-r) = 2*s by omega, show t-s+(s-r) = t-r by omega] at e
    · rw [ite_eq_left (by omega), Nat.mul_assoc]
      exact Nat.mul_le_mul_left _ (by
        simpa [show r-s+(t-r) = t-s by omega] using submul h (r-s) (t-r))
  · split
    · have e := h.shift (a := t-r) (c := s) (by omega) r
      rw [show t-r+r = t by omega, Nat.mul_comm (V t), Nat.mul_comm (V (t-r))] at e
      exact e
    · split
      · have e := h.shift (a := t-r) (c := 2*s-r) (by omega) r
        rw [show t-r+r = t by omega, show 2*s-r+r = 2*s by omega,
          Nat.mul_comm (V t), Nat.mul_comm (V (t-r))] at e
        have u := submul h (r-s) (2*s-r)
        rw [show r-s+(2*s-r) = s by omega] at u
        apply Nat.le_trans (Nat.mul_le_mul_right (V t) u)
        rw [Nat.mul_assoc, Nat.mul_comm (V (2*s)), Nat.mul_assoc]
        exact Nat.mul_le_mul_left _ e
      · rw [Nat.mul_assoc]
        exact Nat.mul_le_mul_left _ (by
          simpa [show r+(t-r) = t by omega] using submul h r (t-r))

theorem adjacent (h : Volume V N) (s r : Nat) :
    ∃ a b, raw V s r = V a * V b ∧ raw V s (r+1) = V a * V (b+1) := by
  by_cases e : r < s
  · exact ⟨0,s+r, by simp [raw, show r ≤ s by omega, h.one],
      by simp [raw, show r+1 ≤ s by omega, h.one, Nat.add_assoc]⟩
  by_cases f : r < 2*s
  · refine ⟨2*s,r-s,?_,?_⟩
    · by_cases g : r = s
      · subst r
        simp [raw, h.one, Nat.two_mul]
      · simp [raw, show ¬ r ≤ s by omega, show r ≤ 2*s by omega]
    · simp [raw, show ¬ r+1 ≤ s by omega, show r+1 ≤ 2*s by omega,
        show r+1-s = r-s+1 by omega]
  refine ⟨s,r,?_,?_⟩
  · by_cases g : r = 2*s
    · subst r
      by_cases j : s = 0
      · simp [j, raw, h.one]
      · simp [raw, show ¬ 2*s ≤ s by omega, show 2*s-s = s by omega]
        exact Nat.mul_comm _ _
    · simp [raw, show ¬ r ≤ s by omega, show ¬ r ≤ 2*s by omega]
  · simp [raw, show ¬ r+1 ≤ s by omega, show ¬ r+1 ≤ 2*s by omega]

theorem lowerStep (h : Volume V N) (s r m : Nat) (l : V m ≤ raw V s r) :
    V (m+1) ≤ raw V s (r+1) := by
  obtain ⟨a,b,u,v⟩ := adjacent h s r
  rw [u] at l
  rw [v]
  by_cases e : b ≤ m
  · apply Nat.le_of_mul_le_mul_right _ (h.pos b)
    apply Nat.le_trans (h.shift e 1)
    rw [Nat.mul_right_comm (V a)]
    exact Nat.mul_le_mul_right _ l
  · exact Nat.le_trans (h.mono (by omega : m+1 ≤ b+1))
      (Nat.le_mul_of_pos_left _ (h.pos a))

theorem P4 (h : Volume V N) (s r m d : Nat) (l : V m ≤ W V N s r) :
    V (m+d) ≤ W V N s (r+d) := by
  induction d with
  | zero => exact l
  | succ d ih =>
    exact Nat.le_min.mpr ⟨h.bound _, lowerStep h s (r+d) (m+d)
      (Nat.le_trans ih (Nat.min_le_right _ _))⟩

theorem P1 (h : Volume V N) (s r d : Nat) : W V N s r ≤ W V N s (r+d) := by
  induction d with
  | zero => exact Nat.le_refl _
  | succ d ih =>
    obtain ⟨a,b,u,v⟩ := adjacent h s (r+d)
    apply Nat.le_trans ih
    unfold W
    rw [u, Nat.add_succ, v]
    exact Nat.le_min.mpr ⟨Nat.min_le_left _ _, Nat.le_trans (Nat.min_le_right _ _)
      (Nat.mul_le_mul_left _ (h.mono (Nat.le_succ b)))⟩

theorem P2 (h : Volume V N) (s r : Nat) :
    W V N s 0 = V s ∧ W V N s r ≤ N := by
  exact ⟨by simp [W,raw,Nat.min_eq_right (h.bound s)],Nat.min_le_left _ _⟩

theorem P3 (h : Volume V N) (s r t : Nat) (e : r ≤ t) :
    W V N s t ≤ W V N s r * V (t-r) := by
  unfold W
  by_cases f : N ≤ raw V s r
  · rw [Nat.min_eq_left f]
    exact Nat.le_trans (Nat.min_le_left _ _) (Nat.le_mul_of_pos_right _ (h.pos _))
  · rw [Nat.min_eq_right (by omega : raw V s r ≤ N)]
    exact Nat.le_trans (Nat.min_le_right _ _) (upperRaw h s r t e)

/- Concrete instantiation for Hamming ball volumes V_n(r) = ∑_{i=0}^{min(r,n)} C(n,i). -/

def choose : Nat → Nat → Nat
  | 0, 0 => 1
  | 0, _+1 => 0
  | _+1, 0 => 1
  | n+1, k+1 => choose n (k+1) + choose n k

def ball (n : Nat) : Nat → Nat
  | 0 => choose n 0
  | r+1 => ball n r + choose n (r+1)

theorem choose_zero (n : Nat) : choose n 0 = 1 := by
  cases n <;> rfl

theorem ball_zero_left : ∀ r, ball 0 r = 1
  | 0 => rfl
  | r+1 => by simp [ball, choose, ball_zero_left r]

theorem ball_zero_right (n : Nat) : ball n 0 = 1 :=
  choose_zero n

theorem ball_succ (n : Nat) : ∀ r, ball (n+1) (r+1) = ball n (r+1) + ball n r
  | 0 => by simp [ball, choose_zero, choose, Nat.add_comm]
  | r+1 => by
    rw [ball, ball_succ n r, choose]
    simp only [ball]
    omega

theorem ball_pos (n r : Nat) : 0 < ball n r := by
  induction r with
  | zero => simp [ball_zero_right]
  | succ r ih => simp [ball]; omega

theorem ball_mono (n : Nat) {a b : Nat} (h : a ≤ b) : ball n a ≤ ball n b := by
  induction h with
  | refl => exact Nat.le_refl _
  | @step m _ ih => simp [ball]; omega

theorem ball_eq_pow : ∀ n r, n ≤ r → ball n r = 2^n
  | 0, r, _ => ball_zero_left r
  | n+1, 0, h => by omega
  | n+1, r+1, h => by
    rw [ball_succ, ball_eq_pow n (r+1) (by omega), ball_eq_pow n r (by omega), Nat.pow_succ]
    omega

theorem ball_min (n r : Nat) : ball n (min r n) = ball n r := by
  by_cases h : r ≤ n
  · rw [Nat.min_eq_left h]
  · rw [Nat.min_eq_right (by omega), ball_eq_pow n n (Nat.le_refl n), ball_eq_pow n r (by omega)]

theorem ball_bound (n r : Nat) : ball n r ≤ 2^n := by
  by_cases h : r ≤ n
  · rw [← ball_eq_pow n n (Nat.le_refl n)]
    exact ball_mono n h
  · rw [ball_eq_pow n r (by omega)]; exact Nat.le_refl _

theorem step_to_shift {f : Nat → Nat} (pos : ∀ x, 0 < f x)
    (step : ∀ {c a}, c ≤ a → f (a+1) * f c ≤ f a * f (c+1))
    {c a : Nat} (h : c ≤ a) : ∀ b, f (a+b) * f c ≤ f a * f (c+b)
  | 0 => by simp
  | b+1 => by
    apply Nat.le_of_mul_le_mul_right _ (pos (a+b))
    calc f (a+(b+1)) * f c * f (a+b)
      _ = f (a+b+1) * (f (a+b) * f c) := by
          rw [← Nat.add_assoc, Nat.mul_assoc, Nat.mul_comm (f c)]
      _ ≤ f (a+b+1) * (f a * f (c+b)) :=
          Nat.mul_le_mul_left _ (step_to_shift pos step h b)
      _ = f a * (f (a+b+1) * f (c+b)) := by
          rw [← Nat.mul_assoc, Nat.mul_comm (f (a+b+1)), Nat.mul_assoc]
      _ ≤ f a * (f (a+b) * f (c+b+1)) :=
          Nat.mul_le_mul_left _ (step (Nat.add_le_add_right h b))
      _ = f a * f (c+(b+1)) * f (a+b) := by
          rw [← Nat.add_assoc, ← Nat.mul_assoc, Nat.mul_right_comm (f a)]

theorem ball_step : ∀ n {c a : Nat}, c ≤ a →
    ball n (a+1) * ball n c ≤ ball n a * ball n (c+1)
  | 0, c, a, _ => by simp [ball_zero_left]
  | n+1, 0, 0, _ => by rw [Nat.mul_comm]; exact Nat.le_refl _
  | n+1, 0, a+1, _ => by
    simp only [ball_zero_right, ball_succ, Nat.mul_one]
    have u := ball_step n (Nat.zero_le (a+1))
    rw [ball_zero_right, Nat.mul_one] at u
    calc ball n (a+1+1) + ball n (a+1)
      _ ≤ ball n (a+1) * ball n 1 + ball n (a+1) := Nat.add_le_add_right u _
      _ ≤ (ball n (a+1) + ball n a) * (ball n 1 + 1) := by
          rw [Nat.add_mul, Nat.mul_add, Nat.mul_add]; omega
  | n+1, c+1, a+1, h => by
    have hc : c ≤ a := by omega
    have h1 := ball_step n (c := c+1) (a := a+1) (by omega)
    have h2 := ball_step n hc
    have h3 := step_to_shift (ball_pos n) (@ball_step n) hc 2
    simp only [ball_succ]
    calc (ball n (a+1+1) + ball n (a+1)) * (ball n (c+1) + ball n c)
      _ = ball n (a+1+1) * ball n (c+1) + ball n (a+2) * ball n c +
          (ball n (a+1) * ball n (c+1) + ball n (a+1) * ball n c) := by
          rw [Nat.add_mul, Nat.mul_add, Nat.mul_add]
      _ ≤ ball n (a+1) * ball n (c+1+1) + ball n (a+1) * ball n (c+1) +
          (ball n a * ball n (c+2) + ball n a * ball n (c+1)) := by omega
      _ = (ball n (a+1) + ball n a) * (ball n (c+1+1) + ball n (c+1)) := by
          rw [Nat.add_mul, Nat.mul_add, Nat.mul_add]

theorem hammingVolume (n : Nat) : Volume (ball n) (2^n) where
  one := ball_zero_right n
  mono := ball_mono n
  bound := ball_bound n
  pos := ball_pos n
  shift h := step_to_shift (ball_pos n) (@ball_step n) h

abbrev profile (n s r : Nat) := W (ball n) (2^n) s r

theorem hammingP1 (n s r d : Nat) : profile n s r ≤ profile n s (r+d) :=
  P1 (hammingVolume n) s r d

theorem hammingP2 (n s r : Nat) :
    profile n s 0 = ball n s ∧ profile n s r ≤ 2^n :=
  P2 (hammingVolume n) s r

theorem hammingP3 (n s r t : Nat) (e : r ≤ t) :
    profile n s t ≤ profile n s r * ball n (t-r) :=
  P3 (hammingVolume n) s r t e

theorem hammingP4 (n s r m d : Nat) (l : ball n m ≤ profile n s r) :
    ball n (m+d) ≤ profile n s (r+d) :=
  P4 (hammingVolume n) s r m d l
end Q20
