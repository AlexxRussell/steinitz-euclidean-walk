module

public import Walk.Edge
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
Two choices subject to a lower bound on the inner product.
The local rounding and opposite-face scalar inequalities use q = 475/1000.
-/
namespace Steps.LowEdge

set_option maxHeartbeats 1300000 in
theorem pair_rule {a f t : ℝ}
    (ha : 409/1000 ≤ a) (ha' : a ≤ 436/1000)
    (hf : 564/1000 ≤ f) (hf' : f ≤ 591/1000)
    (h : 475/1000 + t/4+t^2 < a^2+f^2-2*(50/1000)*a*f) :
    a^2+f*(1-f)+t*(1-t)-5/4*(1-f)*t ≤ 475/1000 := by
  have u := mul_nonneg (sub_nonneg.mpr ha')
    (show 0 ≤ 436/1000+a-2*(50/1000)*f by linarith)
  have v := mul_nonneg (sub_nonneg.mpr hf')
    (show 0 ≤ 591/1000+f-2*(50/1000)*(436/1000) by linarith)
  have lt : t ≤ 108/1000 := by
    by_contra! hn
    linarith only [h,u,v,hn,pow_le_pow_left₀ (by norm_num) hn.le 2]
  have hq := sq_nonneg (f - (1+5/4*t)/2)
  have hs := pow_le_pow_left₀ (show 0 ≤ a by linarith) ha' 2
  linarith only [hq,hs,lt,sq_nonneg (108/1000-t)]

noncomputable def W (X p t : ℝ) : ℝ :=
  (1+p)*(1-t)*((1155/1000:ℝ)^2*(525/1000+t^2)-(1-p^2)*X)
    + (1155/1000:ℝ)^2*p*t*(X+(27/1000)^2/2-1725/1000+(1-t)^2+
        2*(1-t)*(182/1000-p)-95/100*(155/1000-p))

noncomputable def F (p t : ℝ) : ℝ :=
  (1+p)*((1155/1000:ℝ)^2*(525/1000+t^2)-
    (1-p^2)*(725/1000+t^2-15/10000+22/100*(155/1000-p))) +
    (1155/1000:ℝ)^2*p*t*(13/10*(155/1000-p)+54/1000-2*t)

set_option maxHeartbeats 2200000 in
theorem quartic {p t : ℝ} (hp : 0 ≤ p) (hpK : p ≤ 155/1000)
    (ht : 0 ≤ t) (htl : t ≤ 409/1000) :
    F p t ≤ 0 := by
  have mono : F p t ≤ F p (409/1000) := by
    have h1 : 0 ≤ 1-p := by linarith
    have h2 : 0 ≤ (1155/1000:ℝ)^2-(1+p)^2 :=
      sub_nonneg.mpr (pow_le_pow_left₀ (by linarith) (by linarith) 2)
    have h3 := sub_nonneg.mpr hpK
    have h4 := sub_nonneg.mpr htl
    have h5 : 0 ≤ (409/1000-t)*((409/1000+t)*(1-p)*((1155/1000:ℝ)^2-(1+p)^2)+
        (1155/1000:ℝ)^2*p*(13/10*(155/1000-p)+54/1000)) := by positivity
    unfold F
    linarith only [h5]
  let B : ℝ := (1155/1000:ℝ)^2
  let N : ℝ := 924881/1000000
  let L : ℝ := 409/1000
  let c0 := B*(525/1000+L^2)-N
  let c1 := c0+22/100+B*L*(13/10*(155/1000)+54/1000-2*L)
  let c2 := N+22/100-13/10*L*B
  let c3 := N-22/100
  let c4 : ℝ := -22/100
  have expand : F p (409/1000) = Edge.poly c0 c1 c2 c3 c4 p := by
    dsimp [F,Edge.poly,c0,c1,c2,c3,c4,B,L,N]
    ring
  apply mono.trans
  rw [expand]
  apply Edge.quartic_chord (by norm_num : (0:ℝ) < 155/1000) hp hpK
  all_goals norm_num [c0,c1,c2,c3,c4,B,L,N,Edge.poly]

set_option maxHeartbeats 2300000 in
theorem exclusion {X p t : ℝ} (hp : 0 ≤ p) (hpK : p ≤ 155/1000)
    (ht : 0 ≤ t) (htl : t ≤ 409/1000)
    (hx : 725/1000+t^2-15/10000+22/100*(155/1000-p) ≤ X) :
    W X p t ≤ 0 := by
  have h1 : 591/1000 ≤ 1-t := by linarith
  have h2 : 97/100 ≤ 1-p^2 := by linarith [pow_le_pow_left₀ hp hpK 2]
  have h3 : 1 ≤ 1+p := by linarith
  have h4 : 0 ≤ (1+p)*(1-t)*(1-p^2)-(1155/1000:ℝ)^2*p*t := by
    have h5 := mul_le_mul h3 h1 (by norm_num) (by linarith)
    have h6 := mul_le_mul h5 h2 (by norm_num) (by nlinarith)
    linarith only [h6, mul_le_mul hpK htl ht (by norm_num)]
  have ht1 : 0 ≤ 1-t := by linarith
  have factor := mul_nonpos_of_nonneg_of_nonpos ht1 (quartic hp hpK ht htl)
  have loss : 0 ≤ (1155/1000:ℝ)^2*p*t*((15/10000-(27/1000)^2/2)
      +(73/100-7/10*(1-t))*(155/1000-p)) := by
    have hu : 0 ≤ 73/100-7/10*(1-t) := by linarith
    have hv := sub_nonneg.mpr hpK
    exact mul_nonneg (by positivity) (add_nonneg (by norm_num) (mul_nonneg hu hv))
  unfold W
  unfold F at factor
  linarith only [mul_nonneg h4 (sub_nonneg.mpr hx),factor,loss]


/-- A possible exceptional corner has very small aggregate coefficient loss. -/
theorem exceptional {L : ℝ} (hT : L ≤ 173/1000)
    (h : L*(208/1000-L) < 474675/100000000) :
    L < 27/1000 := by
  by_contra! hl
  have hp := mul_nonneg (sub_nonneg.mpr hl) (sub_nonneg.mpr hT)
  linarith only [hp,h,hl]

/-- The two branches for the opposite common bits. -/
theorem average {a L : ℝ} (ha : a ≤ 1) (hL : 0 ≤ L)
    (h : a^2+23/100*L < 84901/10000000 ∨
      (23/100*L < 84901/10000000 ∧
        1-84901/10000000 < (1-a+L/2)^2)) :
    a+L/2 < 93/1000 := by
  rcases h with h | ⟨hl,hu⟩
  · by_contra! hn
    have hpos : 0 ≤ 93/1000-L/2 := by linarith [sq_nonneg a]
    have hs := pow_le_pow_left₀ hpos (show 93/1000-L/2 ≤ a by linarith) 2
    linarith only [hs,h,hL,sq_nonneg L]
  · have hpos : 0 ≤ 1-a+L/2 := by linarith
    by_contra! hn
    have hx : 1-a+L/2 ≤ 995/1000 := by linarith
    linarith only [hu,pow_le_pow_left₀ hpos hx 2]

/-- The average cannot dominate the distance required at both opposite corners. -/
theorem opposite {a L X : ℝ} (hav : a+L/2 < 93/1000) (hx : X^2 ≤ 525/1000) :
    2*(409/1000)*X+L/2+a < 689/1000 := by
  have h : X ≤ 725/1000 := by
    by_contra! hn
    linarith only [hx, pow_le_pow_left₀ (by norm_num) hn.le 2]
  linarith

end Steps.LowEdge

end
