import Target
import Tripod.Pos

theorem wishpool_solution : wishpool_target_prop := by
  intro n
  exact mixed_negative_nonneg n
