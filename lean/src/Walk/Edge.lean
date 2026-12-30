module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
End of the analytic two-endpoint argument in the spatial walk.
The two conclusions multiply the scalar expressions by positive denominators.
The geometric hypotheses that furnish those expressions are separate.
-/
namespace Steps.Edge

theorem root_interval {l : ℝ} (h : 0 < l) (eq : l^2 + 5*l/4 = 9/13) :
    41564052 / 100000000 < l ∧ l < 41564053 / 100000000 := by
  constructor
  · by_contra! h'
    nlinarith [mul_self_le_mul_self h.le h']
  · by_contra! h'
    nlinarith [mul_self_le_mul_self (show (0:ℝ) ≤ 41564053 / 100000000 by norm_num) h']

def poly (a b c d e x : ℝ) := a + x*(b+x*(c+x*(d+x*e)))

theorem quartic_chord {a b c d e x R : ℝ}
    (hR : 0 < R) (hx : 0 ≤ x) (hxr : x ≤ R)
    (ha : a ≤ 0) (hc : 0 ≤ c) (hde : 0 ≤ d+2*R*e) (he : e ≤ 0)
    (hr : poly a b c d e R ≤ 0) : poly a b c d e x ≤ 0 := by
  have rem : 0 ≤ c + (R+x)*d + (R^2+R*x+x^2)*e := by
    have h1 := mul_nonneg (show 0 ≤ R+x by linarith) hde
    have h2 := mul_nonneg (show 0 ≤ R^2+R*x-x^2 by
      nlinarith [mul_self_le_mul_self hx hxr]) (neg_nonneg.mpr he)
    nlinarith only [hc,h1,h2]
  have hchord : 0 ≤ x*poly a b c d e R + (R-x)*a - R*poly a b c d e x := by
    have hs := mul_nonneg (mul_nonneg (mul_nonneg hR.le hx) (sub_nonneg.mpr hxr)) rem
    unfold poly
    linarith only [hs]
  exact nonpos_of_mul_nonpos_right (by
    linarith only [hchord, mul_nonpos_of_nonneg_of_nonpos hx hr,
      mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hxr) ha]) hR

noncomputable def F (q D b p t : ℝ) : ℝ :=
    b^2*(1+p)*(1-q+t^2) - (1+p)*(1-p^2)*(q+1/4+t^2+(253/1000)*(D-p)) +
      b^2*p*t*(8/5*(D-p)-2*t)

noncomputable def G (q D b p t : ℝ) : ℝ :=
    (1+p)*(1-t)*(b^2*(1-q+t^2)-(1-p^2)*(q+1/4+t/2)) +
      b^2*p*t*(t/2-1+(1-t)^2+(2*(1-t)-68/100)*(D-p))

private theorem facts {l q D b : ℝ}
    (hl : 0 < l) (eq : l^2+5*l/4=9/13)
    (hq : q=1-5*l/4) (hD : D=1-2*l) (hb : b=1+D) :
    0 < D ∧ D < 17/100 ∧ b^2 < 137/100 ∧
    b^2*(1-q)=(1-D^2)*(q+1/4) ∧ 48/100 < q ∧ l < 416/1000 := by
  obtain ⟨h1,h2⟩ := root_interval hl eq
  refine ⟨by linarith,by linarith,?_,?_,by linarith,by linarith⟩
  · have h3 : 0 ≤ b := by linarith
    have h4 : b ≤ 117/100 := by linarith
    nlinarith [mul_self_le_mul_self h3 h4]
  · rw [hb,hD,hq]
    ring

set_option maxHeartbeats 1500000 in
theorem large_case {l q D b p t : ℝ}
    (hl : 0 < l) (eq : l^2+5*l/4=9/13)
    (hq : q=1-5*l/4) (hD : D=1-2*l) (hb : b=1+D)
    (hp : 0 ≤ p) (hpD : p ≤ D) (ht : 0 ≤ t) (htl : t ≤ l) :
    F q D b p t ≤ 0 := by
  obtain ⟨d0,du,bu,threshold,ql,lu⟩ := facts hl eq hq hD hb
  have bs : (1+p)^2 ≤ b^2 := by
    exact pow_le_pow_left₀ (by linarith) (by linarith) 2
  have mono : F q D b p t ≤ F q D b p l := by
    have h1 := sub_nonneg.mpr bs
    have h2 : 0 ≤ D-p := sub_nonneg.mpr hpD
    have h3 : 0 ≤ 1-p := by linarith
    have h4 : 0 ≤ l-t := sub_nonneg.mpr htl
    have h5 : 0 ≤ (l-t)*((l+t)*(1-p)*(b^2-(1+p)^2)+b^2*p*(8/5)*(D-p)) := by positivity
    unfold F
    linarith only [h5]
  let N := q+1/4+l^2+253/1000*D
  let c0 := b^2*(1-q+l^2)-N
  let c1 := b^2*(1-q+l^2)+253/1000-N+b^2*l*(8/5*D-2*l)
  let c2 := N+253/1000-8/5*l*b^2
  let c3 := N-253/1000
  let c4 : ℝ := -253/1000
  have expand (y : ℝ) : F q D b y l = poly c0 c1 c2 c3 c4 y := by
    dsimp [F, poly, c0, c1, c2, c3, c4, N]
    ring
  have hright : poly c0 c1 c2 c3 c4 D ≤ 0 := by
    rw [← expand]
    unfold F
    rw [hb]
    rw [hb] at threshold
    linear_combination (1+D)*threshold
  have hleft : c0 ≤ 0 := by
    have hA : b^2 = 88/13-13*l := by
      rw [hb,hD]
      linear_combination 4*eq
    have hB : 1-q+l^2=9/13 := by linarith
    have hmin := (root_interval hl eq).1
    dsimp [c0,N]
    rw [hB,hA]
    linarith
  have hN : 73/100 ≤ N := by
    dsimp [N]
    linarith [sq_nonneg l]
  have hpos : 0 ≤ c2 := by
    have hs := mul_le_mul lu.le bu.le (sq_nonneg b) (by norm_num)
    dsimp [c2]
    linarith only [hN,hs]
  have htail : 0 ≤ c3 + 2*D*c4 := by
    dsimp [c3,c4]
    linarith only [hN,du]
  apply mono.trans
  rw [expand]
  exact quartic_chord d0 hp hpD hleft hpos htail (by norm_num [c4]) hright

set_option maxHeartbeats 1500000 in
theorem small_case {l q D b p t : ℝ}
    (hl : 0 < l) (eq : l^2+5*l/4=9/13)
    (hq : q=1-5*l/4) (hD : D=1-2*l) (hb : b=1+D)
    (hp : 0 ≤ p) (hpD : p ≤ D) (ht : 0 ≤ t) (htl : t ≤ 1/4) :
    G q D b p t ≤ 0 := by
  obtain ⟨d0,du,bu,threshold,ql,_⟩ := facts hl eq hq hD hb
  have hs := pow_le_pow_left₀ hp hpD 2
  have hu : D^2 ≤ (17/100:ℝ)^2 := pow_le_pow_left₀ d0.le du.le 2
  have h0 : b^2*(1-q) - (1-p^2)*(q+1/4) ≤ 0 := by
    nlinarith only [threshold,mul_nonneg (sub_nonneg.mpr hs) (show 0 ≤ q+1/4 by linarith)]
  have h1 : b^2*t - (1-p^2)/2 ≤ -1/10 := by
    have hsq := mul_le_mul bu.le htl ht (by norm_num)
    linarith only [hs,hu,hsq]
  have h2 : 2*b^2*p*(D-p) ≤ (1+p)/10 := by
    have hv : p*(D-p) ≤ (17/100:ℝ)^2/4 := by nlinarith [sq_nonneg (2*p-D)]
    have hsq := mul_le_mul bu.le hv (mul_nonneg hp (sub_nonneg.mpr hpD)) (by norm_num)
    linarith only [hp,hsq]
  have h3 : t/2-1+(1-t)^2+(2*(1-t)-68/100)*(D-p) ≤ 2*(1-t)*(D-p) := by
    nlinarith [mul_le_mul_of_nonneg_left htl ht]
  have hm : 0 ≤ 1-t := by linarith
  have ha : 0 ≤ 1+p := by linarith
  unfold G
  linarith only [mul_nonpos_of_nonneg_of_nonpos (mul_nonneg ha hm) h0,
    mul_le_mul_of_nonneg_left h1 (mul_nonneg (mul_nonneg ha hm) ht),
    mul_le_mul_of_nonneg_left h2 (mul_nonneg hm ht),
    mul_le_mul_of_nonneg_left h3 (mul_nonneg (mul_nonneg (sq_nonneg b) hp) ht)]

end Steps.Edge

end
