-- trureturing-ref: 1161e97e2525bf5f234321685d4420c8c52f30a4
import Target
import D5.S3.Combinatorics.TraceAvoidingArrays.HardinA233127SquareStrip

private theorem hardinA233127_count_eq (n : ℕ) :
    HardinA233127.count n = D5.S3.Combinatorics.TraceAvoidingArrays.HardinA233127SquareStrip.a n := by
  classical
  unfold HardinA233127.count D5.S3.Combinatorics.TraceAvoidingArrays.HardinA233127SquareStrip.a
  apply congrArg Finset.card
  apply Finset.ext
  intro A
  have hFalse : (false : Bool) ≠ true := by decide
  simp only [Finset.mem_filter, Finset.mem_univ, true_and,
    HardinA233127.legal, HardinA233127.allowedPair, HardinA233127.earlier,
    D5.S3.Combinatorics.TraceAvoidingArrays.HardinA233251TriangleStrip.widthLegal,
    D5.S3.Combinatorics.TraceAvoidingArrays.HardinA233254TriangleStrip.rowLegal,
    D5.S3.Combinatorics.TraceAvoidingArrays.HardinA233127SquareStrip.bonds,
    D5.S3.Combinatorics.TraceAvoidingArrays.HardinA233251TriangleStrip.widthNormal,
    hFalse, false_or] <;> exact Iff.rfl

theorem wishpool_solution : wishpool_target_prop := by
  intro n
  simpa only [hardinA233127_count_eq] using
    D5.S3.Combinatorics.TraceAvoidingArrays.HardinA233127SquareStrip.result n
