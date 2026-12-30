module

public import Walk.Edge
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
Scalar consequences for the alternative-pair version at q = 12/25.
X is the scaled variable b²x. F is the expression in the larger branch
multiplied by b²(1+p), and W includes the extra factor (1-t).
-/

namespace Steps.PairEdge

theorem pair_rule {a b c : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 423/1000)
    (hb : b ≤ 585/1000) :
    a^2 + b*(1-b)+c*(1-c)-5/4*(1-b)*(1-c) < 12/25 := by
  have hsq := pow_le_pow_left₀ ha ha' 2
  have h1 := sq_nonneg ((1-c)-(1-5/4*(1-b))/2)
  have h2 := sq_nonneg (585/1000-b)
  linarith only [hsq,h1,h2,hb]

noncomputable def W (X p t : ℝ) : ℝ :=
  (1+p)*(1-t)*((117/100:ℝ)^2*(52/100+t^2)-(1-p^2)*X)
    + (117/100:ℝ)^2*p*t*(X-173/100+(1-t)^2+(2*(1-t)-68/100)*(17/100-p))

noncomputable def F (p t : ℝ) : ℝ :=
  (1+p)*((117/100:ℝ)^2*(52/100+t^2)-
    (1-p^2)*(73/100+t^2+544/100000+1/4*(162/1000-p))) +
    (117/100:ℝ)^2*p*t*(8/5*(162/1000-p)+16/1000-2*t)

set_option maxHeartbeats 1800000 in
theorem large_case {p t : ℝ} (hp : 0 ≤ p) (hpK : p ≤ 162/1000)
    (ht : 0 ≤ t) (htl : t ≤ 415/1000) :
    W (73/100+t^2+544/100000+1/4*(162/1000-p)) p t ≤ 0 := by
  have mono : F p t ≤ F p (415/1000) := by
    have h1 : 0 ≤ 1-p := by linarith
    have h2 : 0 ≤ (117/100:ℝ)^2-(1+p)^2 :=
      sub_nonneg.mpr (pow_le_pow_left₀ (by linarith) (by linarith) 2)
    have h3 := sub_nonneg.mpr hpK
    have h4 := sub_nonneg.mpr htl
    have h5 : 0 ≤ (415/1000-t)*((415/1000+t)*(1-p)*((117/100:ℝ)^2-(1+p)^2)+
        (117/100:ℝ)^2*p*(8/5*(162/1000-p)+16/1000)) := by positivity
    unfold F
    linarith only [h5]
  let B : ℝ := (117/100:ℝ)^2
  let N : ℝ := 948165/1000000
  let L : ℝ := 415/1000
  let c0 := B*(52/100+L^2)-N
  let c1 := c0+1/4+B*L*(8/5*(162/1000)+16/1000-2*L)
  let c2 := N+1/4-8/5*L*B
  let c3 := N-1/4
  let c4 : ℝ := -1/4
  have expand : F p (415/1000) = Edge.poly c0 c1 c2 c3 c4 p := by
    dsimp [F, Edge.poly, c0,c1,c2,c3,c4,B,L,N]
    ring
  have top : F p (415/1000) ≤ 0 := by
    rw [expand]
    apply Edge.quartic_chord (by norm_num : (0:ℝ) < 162/1000) hp hpK
    all_goals norm_num [c0,c1,c2,c3,c4,B,L,N,Edge.poly]
  have ht1 : 0 ≤ 1-t := by linarith
  have factor := mul_nonpos_of_nonneg_of_nonpos ht1 (mono.trans top)
  have h5 : 0 ≤ (117/100:ℝ)^2*p*t*(43/100-2/5*(1-t))*(162/1000-p) :=
    mul_nonneg (mul_nonneg (by positivity) (by linarith)) (by linarith)
  unfold W
  unfold F at factor
  linarith only [factor,h5]

set_option maxHeartbeats 1400000 in
theorem small_case {p t : ℝ} (hp : 0 ≤ p) (hpK : p ≤ 162/1000)
    (ht : 0 ≤ t) (htl : t ≤ 1/4) :
    W (73/100+144/100000+t/2) p t ≤ 0 := by
  have hs := pow_le_pow_left₀ hp hpK 2
  have hm : 0 ≤ 1-t := by linarith
  have ha : 0 ≤ 1+p := by linarith
  have h0 : (117/100:ℝ)^2*(52/100)-(1-p^2)*(73/100+144/100000) ≤ 0 := by
    linarith only [hs]
  have h1 : (117/100:ℝ)^2*t-(1-p^2)/2 ≤ -1/10 := by linarith only [htl,hs]
  have h2 : 73/100+144/100000+t/2-173/100+(1-t)^2+
      (2*(1-t)-68/100)*(17/100-p) ≤ 35/100*(1-t) := by
    nlinarith only [mul_le_mul_of_nonneg_left htl ht,ht,htl,hpK,
      mul_nonneg hp hm]
  have h3 : (117/100:ℝ)^2*p*(35/100) ≤ (1+p)/10 := by linarith
  unfold W
  linarith only [mul_nonpos_of_nonneg_of_nonpos (mul_nonneg ha hm) h0,
    mul_le_mul_of_nonneg_left h1 (mul_nonneg (mul_nonneg ha hm) ht),
    mul_le_mul_of_nonneg_left h2 (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (117/100:ℝ)^2) hp) ht),
    mul_le_mul_of_nonneg_left h3 (mul_nonneg hm ht)]

set_option maxHeartbeats 900000 in
theorem exclusion {X p t : ℝ} (hp : 0 ≤ p) (hpK : p ≤ 162/1000)
    (ht : 0 ≤ t) (htl : t ≤ 415/1000)
    (hx : (t ≤ 1/4 ∧ 73/100+144/100000+t/2 ≤ X) ∨
      73/100+t^2+544/100000+1/4*(162/1000-p) ≤ X) :
    W X p t ≤ 0 := by
  have h1 : 585/1000 ≤ 1-t := by linarith
  have h2 : 97/100 ≤ 1-p^2 := by linarith [pow_le_pow_left₀ hp hpK 2]
  have h3 : 1 ≤ 1+p := by linarith
  have h4 : 0 ≤ (1+p)*(1-t)*(1-p^2)-(117/100:ℝ)^2*p*t := by
    have h5 := mul_le_mul h3 h1 (by norm_num) (by linarith)
    have h6 := mul_le_mul h5 h2 (by norm_num) (by nlinarith)
    linarith only [h6, mul_le_mul hpK htl ht (by norm_num)]
  have close (Y : ℝ) (hl : Y ≤ X) (ok : W Y p t ≤ 0) : W X p t ≤ 0 := by
    unfold W at *
    linarith only [mul_nonneg h4 (sub_nonneg.mpr hl),ok]
  rcases hx with ⟨hm,h⟩ | h
  · exact close _ h (small_case hp hpK ht hm)
  · exact close _ h (large_case hp hpK ht htl)

end Steps.PairEdge

end
