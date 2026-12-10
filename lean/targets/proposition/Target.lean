import Mathlib

abbrev HardinA233127.Array (n : ℕ) := Fin n × Fin 6 → Fin 6

/-- A cell of colour d strictly earlier than (i, j) in row-major order. -/
def HardinA233127.earlier {n : ℕ} (A : HardinA233127.Array n) (i : Fin n)
    (j d : Fin 6) : Prop :=
  ∃ (r : Fin n) (c : Fin 6), (r < i ∨ r = i ∧ c < j) ∧ A (r, c) = d

def HardinA233127.allowedPair (x y : Fin 6) : Prop :=
  x ≠ y ∧ x.val + y.val ≠ 5

/-- The literal array rules in the OEIS A233127 entry. -/
def HardinA233127.legal {n : ℕ} (A : HardinA233127.Array n) : Prop :=
  (∃ i : Fin n, i.val = 0 ∧ A (i, 0) = 0) ∧
    (∀ (i : Fin n) (j : Fin 5), HardinA233127.allowedPair
      (A (i, j.castSucc)) (A (i, j.succ))) ∧
    (∀ (i : Fin n) (h : i.val + 1 < n) (j : Fin 6), HardinA233127.allowedPair
      (A (i, j)) (A (⟨i.val + 1, h⟩, j))) ∧
    (∀ (i : Fin n) (j : Fin 6),
      ((A (i, j) = 2 ∨ A (i, j) = 3 ∨ A (i, j) = 4) →
        HardinA233127.earlier A i j 1) ∧
      (A (i, j) = 3 → HardinA233127.earlier A i j 2))

noncomputable def HardinA233127.count (n : ℕ) : ℕ :=
  open Classical in
  (Finset.univ.filter (fun A : HardinA233127.Array n => HardinA233127.legal A)).card

/-- The OEIS recurrence, with positive heights written as n + 9 through n + 1. -/
def wishpool_target_prop : Prop :=
  ∀ n : ℕ,
    (HardinA233127.count (n + 9) : ℤ) =
      1984 * HardinA233127.count (n + 8) - 1314816 * HardinA233127.count (n + 7) +
      411303936 * HardinA233127.count (n + 6) - 70111985664 * HardinA233127.count (n + 5) +
      6893422510080 * HardinA233127.count (n + 4) -
      389708152569856 * HardinA233127.count (n + 3) +
      11733988091625472 * HardinA233127.count (n + 2) -
      145241087982698496 * HardinA233127.count (n + 1)
