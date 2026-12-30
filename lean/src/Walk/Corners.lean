module

public import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-!
For a spatial endpoint bound at q = 499/1000.
The high error argument uses the three opposite two-bit corners.
The distance-two calculation accepts the rounding and diagonal bounds as hypotheses.
-/
namespace Steps.Corners

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem opposite_face (p u v w : E) :
    ‖p-u-v‖^2 + ‖p-u-w‖^2 + ‖p-v-w‖^2 + ‖p‖^2 =
    ‖u+v+w-(2:ℝ) • p‖^2 + ‖u‖^2 + ‖v‖^2 + ‖w‖^2 := by
  simp only [← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right,
    inner_add_left, inner_add_right, real_inner_smul_right,
    real_inner_comm]
  ring

private theorem term_bound (a : ℝ) (x : E) (hx : ‖x‖ ≤ 1)
    (hl : 8747/20000 ≤ a) (hh : a ≤ 11253/20000) :
    ‖(1-2*a) • x‖ ≤ (1253:ℝ)/10000 := by
  rw [norm_smul,Real.norm_eq_abs]
  have ha : |1 - 2*a| ≤ (1253 : ℝ)/10000 := abs_le.mpr ⟨by linarith,by linarith⟩
  exact (mul_le_mul_of_nonneg_left hx (abs_nonneg _)).trans (by simpa using ha)

theorem high_error (p u v w : E) (a b c : ℝ)
    (hu : ‖u‖ ≤ 1) (hv : ‖v‖ ≤ 1) (hw : ‖w‖ ≤ 1)
    (hp : p = a • u + b • v + c • w)
    (ha : 8747/20000 ≤ a) (hab : a ≤ b) (hbc : b ≤ c)
    (bad : 1749/1000 < ‖p‖^2)
    (huv : 499/1000 < ‖p-u-v‖^2) (huw : 499/1000 < ‖p-u-w‖^2)
    (hvw : 499/1000 < ‖p-v-w‖^2) : 11253/20000 < c := by
  by_contra! hc
  have ea := term_bound a u hu ha (hab.trans (hbc.trans hc))
  have eb := term_bound b v hv (ha.trans hab) (hbc.trans hc)
  have ec := term_bound c w hw ((ha.trans hab).trans hbc) hc
  have err : ‖u+v+w-(2:ℝ) • p‖ ≤ (3759:ℝ)/10000 := by
    rw [show u+v+w-(2:ℝ) • p = (1-2*a) • u + (1-2*b) • v + (1-2*c) • w by rw [hp]; module]
    exact (norm_add_le _ _).trans ((add_le_add ((norm_add_le _ _).trans (add_le_add ea eb)) ec).trans (by norm_num))
  have sq (x : E) (y : ℝ) (hxy : ‖x‖ ≤ y) : ‖x‖^2 ≤ y^2 :=
    pow_le_pow_left₀ (norm_nonneg _) hxy 2
  linarith only [opposite_face p u v w, bad, huv,huw,hvw, sq _ _ hu, sq _ _ hv,
    sq _ _ hw, sq _ _ err]

theorem changed_pair {t r s f g : ℝ} (ht : 0 ≤ t)
    (ht' : t < 8/1000) (hr : 0 ≤ r)
    (rounded : r^2 ≤ 2*(1/1000+t^2)) (err : 0 ≤ s) (hs : s ≤ r+t)
    (hf : f ≤ (1+s)^2) (hg : g ≤ 1-499/1000+s^2) :
    f+g < 1749/1000 := by
  have h1 : r < 47/1000 := by
    nlinarith [mul_self_le_mul_self ht ht'.le]
  have h2 : s ≤ 55/1000 := by linarith
  nlinarith [mul_self_le_mul_self err h2]

theorem flip_threshold (a : ℝ) (ha : 0 ≤ a)
    (h : 499/1000 < a^2+4/13) : 8747/20000 < a := by
  by_contra! hc
  nlinarith [mul_self_le_mul_self ha hc]

end Steps.Corners

end
