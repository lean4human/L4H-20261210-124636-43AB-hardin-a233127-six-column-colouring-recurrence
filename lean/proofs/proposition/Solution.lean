-- trureturing-ref: 1161e97e2525bf5f234321685d4420c8c52f30a4
import Target
import D5.S3.Combinatorics.TraceAvoidingArrays.HardinA233127SquareStrip

open D5.S3.Combinatorics.TraceAvoidingArrays

private theorem hardinA233127_legal_iff {n : ℕ} (A : HardinA233127.Array n) :
    HardinA233127.legal A ↔ HardinA233251TriangleStrip.widthLegal
      HardinA233254TriangleStrip.rowLegal HardinA233127SquareStrip.bonds A := by
  unfold HardinA233127.legal HardinA233251TriangleStrip.widthLegal
  refine and_congr Iff.rfl (and_congr ?_ (and_congr ?_ ?_))
  · simp only [HardinA233127.allowedPair, HardinA233254TriangleStrip.rowLegal]
  · simp only [HardinA233127.allowedPair, HardinA233127SquareStrip.bonds,
      HardinA233251TriangleStrip.colour_bond_iff]
  · -- The upstream prefix test uses the same witnesses and two initially false flags.
    change _ ↔ ∀ (i : Fin n) (j : Fin 6),
      ((A (i, j) = 2 ∨ A (i, j) = 3 ∨ A (i, j) = 4) →
        false = true ∨ HardinA233127.earlier A i j 1) ∧
      (A (i, j) = 3 → false = true ∨ HardinA233127.earlier A i j 2)
    have hInitial : (false = true) ↔ False := by decide
    simp only [hInitial, false_or]

private theorem hardinA233127_count_eq (n : ℕ) :
    HardinA233127.count n = HardinA233127SquareStrip.a n := by
  classical
  unfold HardinA233127.count HardinA233127SquareStrip.a
  apply congrArg Finset.card
  apply Finset.ext
  intro A
  simpa only [Finset.mem_filter, Finset.mem_univ, true_and] using hardinA233127_legal_iff A

theorem wishpool_solution : wishpool_target_prop := by
  intro n
  simpa only [hardinA233127_count_eq] using HardinA233127SquareStrip.result n
