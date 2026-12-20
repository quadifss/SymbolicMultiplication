import Mathlib

namespace SymbolicMultiplication

-- ========================================
-- 1. 数字を表す記号の集合 D
-- ========================================

inductive D where
  | zero : D
  | succ : D → D
  deriving DecidableEq, Repr


-- ========================================
-- 2. 符号化写像 e : Nat → D
-- ========================================

def e : Nat → D
  | 0 => D.zero
  | n + 1 => D.succ (e n)


-- ========================================
-- 3. 復号写像 d : D → Nat
-- ========================================

def d : D → Nat
  | D.zero => 0
  | D.succ x => Nat.succ (d x)


-- 復号と符号化の合成は恒等写像
theorem decode_encode (n : Nat) :
    d (e n) = n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change Nat.succ (d (e n)) = Nat.succ n
    rw [ih]


-- 符号化と復号の合成も恒等写像
theorem encode_decode (x : D) :
    e (d x) = x := by
  induction x with
  | zero => rfl
  | succ x ih =>
    change D.succ (e (d x)) = D.succ x
    rw [ih]


-- 復号写像 d の単射性
theorem d_injective : Function.Injective d := by
  intro x y h
  calc
    x = e (d x) := (encode_decode x).symm
    _ = e (d y) := congrArg e h
    _ = y := encode_decode y


-- ========================================
-- 4. 記号上の加法 A
-- ========================================

def A (x : D) : D → D
  | D.zero => x
  | D.succ y => D.succ (A x y)


-- 加法の実装の正当性
theorem A_correct (x y : D) :
    d (A x y) = d x + d y := by
  induction y with
  | zero => rfl
  | succ y ih =>
    change Nat.succ (d (A x y)) =
      d x + Nat.succ (d y)
    rw [ih, Nat.add_succ]


-- ========================================
-- 5. 記号上の乗法 M
-- ========================================

def M (x : D) : D → D
  | D.zero => D.zero
  | D.succ y => A (M x y) x


-- 乗法の実装の正当性
theorem M_correct (x y : D) :
    d (M x y) = d x * d y := by
  induction y with
  | zero => rfl
  | succ y ih =>
    change d (A (M x y) x) =
      d x * Nat.succ (d y)
    rw [A_correct, ih, Nat.mul_succ]


-- 記号上の乗法 M の交換法則
theorem M_comm (x y : D) :
    M x y = M y x := by
  apply d_injective
  calc
    d (M x y) = d x * d y := M_correct x y
    _ = d y * d x := Nat.mul_comm _ _
    _ = d (M y x) := (M_correct y x).symm


-- ========================================
-- 6. 数式の構文を表す集合 S
-- ========================================

inductive S where
  | mul : D → D → S
  deriving DecidableEq, Repr


-- ========================================
-- 7. 構文生成写像 s : D × D → S
-- ========================================

def s (x y : D) : S :=
  S.mul x y


-- 構文が等しいことと
-- 第1・第2因子が等しいことの関係
theorem s_eq_iff (x y u v : D) :
    s x y = s u v ↔ x = u ∧ y = v := by
  simp [s]


-- 引数が異なる場合、
-- 交換によって生成される構文は異なる
theorem s_noncomm (x y : D) (h : x ≠ y) :
    s x y ≠ s y x := by
  intro heq
  exact h ((s_eq_iff x y y x).mp heq).1


-- ========================================
-- 8. 構文の評価写像 c : S → D
-- ========================================

def c : S → D
  | S.mul x y => M x y


-- 構文生成と評価の合成は M に一致
theorem c_s (x y : D) :
    c (s x y) = M x y := by
  rfl


-- 構文の評価結果は交換に対して不変
theorem c_s_comm (x y : D) :
    c (s x y) = c (s y x) := by
  change M x y = M y x
  exact M_comm x y


-- ========================================
-- 9. 全体の合成写像 F
-- ========================================

def F (a b : Nat) : Nat :=
  d (c (s (e a) (e b)))


-- F が自然数上の乗法に一致すること
theorem F_correct (a b : Nat) :
    F a b = a * b := by
  change d (M (e a) (e b)) = a * b
  simp only [M_correct, decode_encode]


-- F の交換法則
theorem F_comm (a b : Nat) :
    F a b = F b a := by
  calc
    F a b = a * b := F_correct a b
    _ = b * a := Nat.mul_comm a b
    _ = F b a := (F_correct b a).symm


-- ========================================
-- 10. 構文の相違と値の同一性の両立
-- ========================================

theorem syntax_and_value (a b : Nat)
    (h : a ≠ b) :
    s (e a) (e b) ≠ s (e b) (e a) ∧
    F a b = F b a := by
  constructor
  · apply s_noncomm
    intro heq
    apply h
    calc
      a = d (e a) := (decode_encode a).symm
      _ = d (e b) := congrArg d heq
      _ = b := decode_encode b
  · exact F_comm a b


-- 構文生成写像 s において、引数を交換しても構文が
-- 等しくなるための必要十分条件は、二つの引数が等しいことである。
theorem s_swap_eq_iff (x y : D) :
    s x y = s y x ↔ x = y := by
  constructor
  · intro h
    exact ((s_eq_iff x y y x).mp h).1
  · intro h
    subst y
    rfl

-- 構文生成写像 s が交換不変性を満たさないことを示す
-- 具体的な反例が存在する。
theorem s_exists_counterexample :
    ∃ x y : D, s x y ≠ s y x := by
  exact ⟨e 2, e 9, by decide⟩

-- ========================================
-- 11. 具体例：2 × 9 と 9 × 2
-- ========================================

theorem example_syntax :
    s (e 2) (e 9) ≠ s (e 9) (e 2) := by
  decide

theorem example_symbol :
    c (s (e 2) (e 9)) =
    c (s (e 9) (e 2)) := by
  exact c_s_comm (e 2) (e 9)

theorem example_value :
    F 2 9 = F 9 2 := by
  exact F_comm 2 9

theorem example_result :
    F 2 9 = 18 ∧ F 9 2 = 18 := by
  decide


-- ========================================
-- 12. 実行結果と依存公理の確認
-- ========================================

#eval F 2 9
#eval F 9 2

#print axioms M_correct
#print axioms M_comm
#print axioms s_noncomm
#print axioms F_correct
#print axioms F_comm
#print axioms syntax_and_value
#print axioms s_eq_iff
#print axioms s_swap_eq_iff
#print axioms s_exists_counterexample
#print axioms c_s_comm

end SymbolicMultiplication
