import Target
import TowerProof

theorem wishpool_solution : wishpool_target_prop := by
  intro k
  exact ⟨GridTower.width₁ (k+1),fun h _ => GridTower.positive k h,
    GridTower.growth₁ (k+1),GridTower.upper k,GridTower.no_lower k⟩
