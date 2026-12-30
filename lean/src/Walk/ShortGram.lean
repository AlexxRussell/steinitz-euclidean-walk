module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
Positive definiteness test in the seven-label argument.
The input bounds on the Gram entries and the projection onto a plane
remain separate geometric arguments.
-/
namespace Steps.ShortGram
noncomputable def lower (t : ℝ) := 13*t/12-1-(t-1)/16
noncomputable def err (t : ℝ) := 13*(t-1)/16
noncomputable def big : ℝ := 47/48

theorem margin {t : ℝ} (h1 : 1 ≤ t) (h2 : t ≤ 4/3) :
    big*(5/1692) ≤ big*(lower t-err t)-2*(err t)^2 := by
  have h := mul_nonneg (sub_nonneg.mpr h1) (sub_nonneg.mpr h2)
  unfold big lower err
  linarith only [h,h2]

theorem worst {t x y z : ℝ} (h1 : 1 ≤ t) (h2 : t ≤ 4/3)
    (hn : 0 < x^2+y^2+z^2) :
    0 < lower t*(x^2+y^2)+big*z^2-2*err t*(x*y+y*z+z*x) := by
  have hp : 0 < big := by norm_num [big]
  have hd : 0 ≤ err t := by unfold err; linarith
  have h : 0 < big*(lower t-err t)-2*(err t)^2 :=
    lt_of_lt_of_le (by positivity) (margin h1 h2)
  have eq : big*(lower t*(x^2+y^2)+big*z^2-2*err t*(x*y+y*z+z*x)) =
      (big*z-err t*(x+y))^2 +
      (big*err t+(err t)^2)*(x-y)^2 +
      (big*(lower t-err t)-2*(err t)^2)*(x^2+y^2) := by ring
  by_cases hxy : 0 < x^2+y^2
  · apply pos_of_mul_pos_right _ hp.le
    rw [eq]
    positivity
  · have hx : x = 0 := by nlinarith [sq_nonneg x,sq_nonneg y]
    have hy : y = 0 := by nlinarith [sq_nonneg x,sq_nonneg y]
    subst x
    subst y
    simp at hn ⊢
    exact mul_pos hp hn

theorem offdiag {p d x y : ℝ} (hp : |p| ≤ d) :
    -d*|x| * |y| ≤ p*x*y := by
  have hl : |p*x*y| ≤ d*|x| * |y| := by
    rw [abs_mul,abs_mul]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hp (abs_nonneg x)) (abs_nonneg y)
  linarith only [hl,neg_le_abs (p*x*y)]

theorem positive {t a b c r s u : ℝ} (h1 : 1 ≤ t) (h2 : t ≤ 4/3)
    (ha : lower t ≤ a) (hb : lower t ≤ b) (hc : big ≤ c)
    (hr : |r| ≤ err t) (hs : |s| ≤ err t) (hu : |u| ≤ err t)
    (x y z : ℝ) (hn : 0 < x^2+y^2+z^2) :
    0 < a*x^2+b*y^2+c*z^2+2*(r*x*y+s*y*z+u*z*x) := by
  have h : 0 < |x|^2+|y|^2+|z|^2 := by simpa only [sq_abs] using hn
  have hw := worst h1 h2 h
  rw [sq_abs,sq_abs,sq_abs] at hw
  linarith only [hw, mul_le_mul_of_nonneg_right ha (sq_nonneg x),
    mul_le_mul_of_nonneg_right hb (sq_nonneg y),mul_le_mul_of_nonneg_right hc (sq_nonneg z),
    offdiag (x:=x) (y:=y) hr,offdiag (x:=y) (y:=z) hs,offdiag (x:=z) (y:=x) hu]

end Steps.ShortGram

end
