module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Volume I, Q18. The two parity lower bounds

A permutation sends positions to labels. Prefixes have length k, so the
positions in them are exactly 0,...,k-1. All sums are over labels or positions,
never over a set of vector values.
-/

noncomputable section

namespace Steps
namespace Parity

open Finset
open Filter Topology

abbrev Space := EuclideanSpace ℝ (Fin 3)

variable {n m r : ℕ}

/-- The sum of the first k steps of the permutation σ. -/
def partialSum (w : Fin n → Space) (σ : Equiv.Perm (Fin n)) (k : ℕ) : Space :=
  ∑ i : Fin n, if i.val < k then w (σ i) else 0

/-- Label f is at position zero, and label l is at position n-1. -/
def AtEnds (σ : Equiv.Perm (Fin n)) (f l : Fin n) : Prop :=
  (σ.symm f).val = 0 ∧ (σ.symm l).val + 1 = n

/-- Admissible lists may contain short, zero, or repeated steps. -/
def Admissible (w : Fin n → Space) : Prop :=
  (∀ i, ‖w i‖ ≤ 1) ∧ ∑ i, w i = 0

def Within (w : Fin n → Space) (σ : Equiv.Perm (Fin n)) (R : ℝ) : Prop :=
  ∀ k : ℕ, k ≤ n → ‖partialSum w σ k‖ ≤ R

def FreeBound (R : ℝ) : Prop :=
  ∀ (n : ℕ) (w : Fin n → Space), Admissible w →
    ∃ σ : Equiv.Perm (Fin n), Within w σ R

def PrescribedBound (R : ℝ) : Prop :=
  ∀ (n : ℕ) (w : Fin n → Space), Admissible w →
    ∀ f l : Fin n, f ≠ l → ∃ σ : Equiv.Perm (Fin n), AtEnds σ f l ∧ Within w σ R

/-! ## Counting designated labels in an arbitrary order -/

section Count

variable {ι : Type} [Fintype ι]

/-- Positions of the designated labels are given by pos. -/
def countBefore (pos : ι → Fin n) (k : ℕ) : ℕ :=
  (univ.filter fun i => (pos i).val < k).card

private lemma count_step {pos : ι → Fin n} (hi : Function.Injective pos) (k : ℕ) :
    countBefore pos (k + 1) ≤ countBefore pos k + 1 := by
  classical
  let A := univ.filter fun i => (pos i).val < k
  let B := univ.filter fun i => (pos i).val = k
  have sub : (univ.filter fun i => (pos i).val < k + 1) ⊆ A ∪ B := by
    intro i h
    simp only [A, B, mem_union, mem_filter, mem_univ, true_and] at h ⊢
    omega
  have hB : B.card ≤ 1 := by
    apply card_le_one.mpr
    intro i h j h'
    exact hi (Fin.ext (((mem_filter.mp h).2).trans ((mem_filter.mp h').2).symm))
  exact (card_le_card sub).trans ((card_union_le A B).trans (Nat.add_le_add_left hB _))

/-- With more than m designated labels, the count equals m at a proper prefix.
Injectivity prevents any jump across m. -/
theorem count_crossing (pos : ι → Fin n) (hi : Function.Injective pos)
    (hm : 0 < m) (hmore : m < Fintype.card ι) :
    ∃ k, 0 < k ∧ k < n ∧ countBefore pos k = m := by
  have hz : countBefore pos 0 = 0 := by simp [countBefore]
  have hn : countBefore pos n = Fintype.card ι := by
    simp [countBefore]
  have reach (b : ℕ) (hb : m ≤ countBefore pos b) :
      ∃ k ≤ b, countBefore pos k = m := by
    induction b with
    | zero => omega
    | succ b ih =>
      by_cases h : m ≤ countBefore pos b
      · obtain ⟨k, hk, he⟩ := ih h
        exact ⟨k, Nat.le_succ_of_le hk, he⟩
      · have := count_step hi b
        exact ⟨b + 1, le_rfl, by omega⟩
  obtain ⟨k, hk, he⟩ := reach n (by omega)
  refine ⟨k, ?_, ?_, he⟩
  · by_contra! h
    have : k = 0 := by omega
    subst k
    omega
  · by_contra! h
    have : k = n := by omega
    subst k
    omega

private lemma count_sum (pos : (Fin m ⊕ Fin m) → Fin n) (k : ℕ) :
    countBefore pos k =
      countBefore (fun i => pos (.inl i)) k + countBefore (fun i => pos (.inr i)) k := by
  simp only [countBefore, card_filter, Fintype.sum_sum_type]

private lemma sum_copies (pos : ι → Fin n) (k : ℕ) (v : Space) :
    (∑ i, if (pos i).val < k then v else 0) = countBefore pos k • v := by
  rw [countBefore, ← sum_filter, sum_const]

end Count

/-! ## Indexed lists with two repeated blocks and r extra labels -/

/-- Concatenation gives distinct labels even when vector values agree. -/
def label (m r : ℕ) : ((Fin m ⊕ Fin m) ⊕ Fin r) ≃ Fin (m + m + r) :=
  (Equiv.sumCongr finSumFinEquiv (Equiv.refl _)).trans finSumFinEquiv

def blocks (m : ℕ) (u v : Space) (extra : Fin r → Space)
    (i : Fin (m + m + r)) : Space :=
  Sum.elim (Sum.elim (fun _ => u) (fun _ => v)) extra ((label m r).symm i)

private lemma blocks_unit (u v : Space) (extra : Fin r → Space)
    (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (he : ∀ i, ‖extra i‖ = 1)
    (i : Fin (m + m + r)) : ‖blocks m u v extra i‖ = 1 := by
  unfold blocks
  rcases (label m r).symm i with (j | j) | j
  · exact hu
  · exact hv
  · exact he j

private lemma blocks_total (m : ℕ) (u v : Space) (extra : Fin r → Space) :
    ∑ i, blocks m u v extra i = m • u + m • v + ∑ j, extra j := by
  rw [← (label m r).sum_comp (blocks m u v extra)]
  simp [blocks, Fintype.sum_sum_type]

/-- At the crossing the counts p,q sum to m. The other labels contribute
exactly according to their positions, with no assumptions on their order. -/
theorem blocks_crossing (hm : 0 < m) (u v : Space) (extra : Fin r → Space)
    (σ : Equiv.Perm (Fin (m + m + r))) :
    ∃ k, 0 < k ∧ k < m + m + r ∧ ∃ p q : ℕ, p + q = m ∧
      partialSum (blocks m u v extra) σ k = p • u + q • v +
        ∑ j : Fin r, if (σ.symm (label m r (.inr j))).val < k then extra j else 0 := by
  let e := (label m r).trans σ.symm
  let pos : (Fin m ⊕ Fin m) → Fin (m + m + r) := fun i => e (.inl i)
  have hi : Function.Injective pos := e.injective.comp Sum.inl_injective
  obtain ⟨k, hk, hn, hc⟩ := count_crossing pos hi hm (by
    rw [Fintype.card_sum, Fintype.card_fin]
    omega)
  rw [count_sum] at hc
  refine ⟨k, hk, hn, _, _, hc, ?_⟩
  unfold partialSum
  rw [← e.sum_comp (fun i => if i.val < k then blocks m u v extra (σ i) else 0)]
  simp only [pos, e, Equiv.trans_apply, Equiv.apply_symm_apply, blocks,
    Equiv.symm_apply_apply, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr]
  rw [sum_copies (fun i : Fin m => σ.symm (label m r (.inl (.inl i)))) k u,
      sum_copies (fun i : Fin m => σ.symm (label m r (.inl (.inr i)))) k v]

/-! ## Euclidean calculation at the crossing -/

def drift (m : ℕ) : ℝ := 1 / (2 * (m : ℝ))

def freeA (m : ℕ) : ℝ := √(1 - 2 * drift m ^ 2)
def fixedA (m : ℕ) : ℝ := √(1 - drift m ^ 2)

def tilted (x t z : ℝ) : Space := !₂[x, -t, -z]
def yUnit : Space := !₂[0, 1, 0]
def zUnit : Space := !₂[0, 0, 1]

private lemma mul_drift (hm : 0 < m) : (m : ℝ) * drift m = 1 / 2 := by
  have hp : 0 < (m : ℝ) := by exact_mod_cast hm
  unfold drift
  field_simp

private lemma drift_sq (hm : 0 < m) : drift m ^ 2 ≤ 1 / 4 := by
  have h : (1 : ℝ) ≤ m := by exact_mod_cast (show 1 ≤ m from hm)
  have hd : 0 ≤ drift m := by unfold drift; positivity
  have hu : drift m ≤ 1 / 2 := by
    rw [← mul_drift hm]
    exact le_mul_of_one_le_left hd h
  nlinarith

lemma freeA_sq (hm : 0 < m) : freeA m ^ 2 = 1 - 2 * drift m ^ 2 := by
  exact Real.sq_sqrt (by linarith [drift_sq hm])

lemma fixedA_sq (hm : 0 < m) : fixedA m ^ 2 = 1 - drift m ^ 2 := by
  exact Real.sq_sqrt (by linarith [drift_sq hm])

private lemma norm_sq (w : Space) : ‖w‖ ^ 2 = w 0 ^ 2 + w 1 ^ 2 + w 2 ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]

private lemma unit_of_sq (w : Space) (h : w 0 ^ 2 + w 1 ^ 2 + w 2 ^ 2 = 1) :
    ‖w‖ = 1 := by
  apply (sq_eq_sq₀ (norm_nonneg w) zero_le_one).mp
  rw [norm_sq, h, one_pow]

private lemma y_unit : ‖yUnit‖ = 1 := by
  apply unit_of_sq
  change (0 : ℝ) ^ 2 + 1 ^ 2 + 0 ^ 2 = 1
  norm_num

private lemma z_unit : ‖zUnit‖ = 1 := by
  apply unit_of_sq
  change (0 : ℝ) ^ 2 + 0 ^ 2 + 1 ^ 2 = 1
  norm_num

/-- An odd number of signed copies cannot give zero imbalance. -/
theorem imbalance {p q : ℕ} (ho : Odd m) (hpq : p + q = m) (a : ℝ) :
    a ^ 2 ≤ (((p : ℝ) - q) * a) ^ 2 := by
  obtain ⟨j, hj⟩ := ho
  have h : p + 1 ≤ q ∨ q + 1 ≤ p := by omega
  rw [mul_pow]
  apply le_mul_of_one_le_left (sq_nonneg a)
  rcases h with h | h
  · have h' : (p : ℝ) + 1 ≤ q := by exact_mod_cast h
    nlinarith [sq_nonneg ((p : ℝ) - q + 1)]
  · have h' : (q : ℝ) + 1 ≤ p := by exact_mod_cast h
    nlinarith [sq_nonneg ((p : ℝ) - q - 1)]

private lemma crossing_sq (p q : ℕ) (a t z : ℝ) (w : Space) :
    ‖p • tilted a t z + q • tilted (-a) t z + w‖ ^ 2 =
      (((p : ℝ) - q) * a + w 0) ^ 2 +
      (w 1 - ((p + q : ℕ) : ℝ) * t) ^ 2 + (w 2 - ((p + q : ℕ) : ℝ) * z) ^ 2 := by
  rw [norm_sq]
  simp [tilted, nsmul_eq_mul]
  ring

/-! ## Free family -/

def freeWalk (m : ℕ) : Fin (m + m + 2) → Space :=
  blocks m (tilted (freeA m) (drift m) (drift m))
    (tilted (-freeA m) (drift m) (drift m)) ![yUnit, zUnit]

theorem free_unit (hm : 0 < m) (i : Fin (m + m + 2)) : ‖freeWalk m i‖ = 1 := by
  unfold freeWalk
  apply blocks_unit
  · apply unit_of_sq
    simp [tilted, freeA_sq hm]
    ring
  · apply unit_of_sq
    simp [tilted, freeA_sq hm]
    ring
  · intro j
    fin_cases j <;> simp [y_unit, z_unit]

theorem free_total (hm : 0 < m) : ∑ i, freeWalk m i = 0 := by
  unfold freeWalk
  rw [blocks_total, Fin.sum_univ_two]
  apply PiLp.ext
  intro i
  fin_cases i <;> simp [tilted, yUnit, zUnit, nsmul_eq_mul] <;> linarith [mul_drift hm]

theorem free_hit (ho : Odd m) (σ : Equiv.Perm (Fin (m + m + 2))) :
    ∃ k, 0 < k ∧ k < m + m + 2 ∧
      3 / 2 - 2 * drift m ^ 2 ≤ ‖partialSum (freeWalk m) σ k‖ ^ 2 := by
  have hm : 0 < m := ho.pos
  obtain ⟨k, hk, hn, p, q, hpq, hs⟩ :=
    blocks_crossing hm (tilted (freeA m) (drift m) (drift m))
      (tilted (-freeA m) (drift m) (drift m)) ![yUnit, zUnit] σ
  refine ⟨k, hk, hn, ?_⟩
  unfold freeWalk
  rw [hs, Fin.sum_univ_two, crossing_sq, hpq, mul_drift hm]
  have hx := imbalance ho hpq (freeA m)
  rw [freeA_sq hm] at hx
  split_ifs <;> simp [yUnit, zUnit] <;> linarith only [hx]

/-! ## Prescribed family from the sharpness construction -/

def fixedWalk (m : ℕ) : Fin (m + m + 3) → Space :=
  blocks m (tilted (fixedA m) (drift m) 0)
    (tilted (-fixedA m) (drift m) 0) ![yUnit, zUnit, -zUnit]

def firstLabel (m : ℕ) : Fin (m + m + 3) := label m 3 (.inr 1)
def lastLabel (m : ℕ) : Fin (m + m + 3) := label m 3 (.inr 2)

theorem fixed_labels (m : ℕ) :
    firstLabel m ≠ lastLabel m ∧ fixedWalk m (firstLabel m) = zUnit ∧
      fixedWalk m (lastLabel m) = -zUnit := by
  constructor
  · intro h
    have he : (1 : Fin 3) = 2 := Sum.inr.inj ((label m 3).injective h)
    exact (by decide : (1 : Fin 3) ≠ 2) he
  · simp [firstLabel, lastLabel, fixedWalk, blocks]

theorem fixed_unit (hm : 0 < m) (i : Fin (m + m + 3)) : ‖fixedWalk m i‖ = 1 := by
  unfold fixedWalk
  apply blocks_unit
  · apply unit_of_sq
    simp [tilted, fixedA_sq hm]
  · apply unit_of_sq
    simp [tilted, fixedA_sq hm]
  · intro j
    fin_cases j <;> simp [y_unit, z_unit]

theorem fixed_total (hm : 0 < m) : ∑ i, fixedWalk m i = 0 := by
  unfold fixedWalk
  rw [blocks_total, Fin.sum_univ_three]
  apply PiLp.ext
  intro i
  fin_cases i <;> simp [tilted, yUnit, zUnit, nsmul_eq_mul]
  linarith [mul_drift hm]

theorem fixed_hit (ho : Odd m) (σ : Equiv.Perm (Fin (m + m + 3)))
    (hσ : AtEnds σ (firstLabel m) (lastLabel m)) :
    ∃ k, 0 < k ∧ k < m + m + 3 ∧
      9 / 4 - drift m ^ 2 ≤ ‖partialSum (fixedWalk m) σ k‖ ^ 2 := by
  have hm : 0 < m := ho.pos
  obtain ⟨k, hk, hn, p, q, hpq, hs⟩ :=
    blocks_crossing hm (tilted (fixedA m) (drift m) 0)
      (tilted (-fixedA m) (drift m) 0) ![yUnit, zUnit, -zUnit] σ
  have hf : (σ.symm (label m 3 (.inr 1))).val < k := hσ.1.trans_lt hk
  have hl : ¬ (σ.symm (label m 3 (.inr 2))).val < k := by
    have he := hσ.2
    unfold lastLabel at he
    omega
  refine ⟨k, hk, hn, ?_⟩
  unfold fixedWalk
  rw [hs, Fin.sum_univ_three, ite_eq_left hf, ite_eq_right hl, crossing_sq, hpq, mul_drift hm]
  have hx := imbalance ho hpq (fixedA m)
  rw [fixedA_sq hm] at hx
  split_ifs <;> simp [yUnit, zUnit] <;> linarith only [hx]

/-- The endpoint constraints are realizable. Swapping the first position
with the positive vertical step leaves the final negative step in place. -/
theorem fixed_order (m : ℕ) :
    ∃ σ : Equiv.Perm (Fin (m + m + 3)), AtEnds σ (firstLabel m) (lastLabel m) := by
  have hl : (lastLabel m).val = m + m + 2 := rfl
  have hne : lastLabel m ≠ 0 := by
    intro h
    have he := congrArg Fin.val h
    rw [hl, Fin.val_zero] at he
    omega
  refine ⟨Equiv.swap 0 (firstLabel m), ?_⟩
  unfold AtEnds
  rw [Equiv.symm_swap, Equiv.swap_apply_right,
    Equiv.swap_apply_of_ne_of_ne hne (fixed_labels m).1.symm, hl]
  exact ⟨rfl, rfl⟩

/-! ## Odd subsequence and sharp lower bounds -/

private lemma drift_limit :
    Tendsto (fun j : ℕ => drift (2 * j + 1)) atTop (𝓝 0) := by
  have ht : Tendsto (fun j : ℕ => 2 * j + 1) atTop atTop :=
    tendsto_atTop_mono (f := id) (by intro j; change j ≤ 2 * j + 1; omega) tendsto_id
  simpa only [Function.comp_def, div_div, drift] using
    (tendsto_const_div_atTop_nhds_zero_nat ((1 : ℝ) / 2)).comp ht

theorem free_sq_limit :
    Tendsto (fun j : ℕ => 3 / 2 - 2 * drift (2 * j + 1) ^ 2) atTop (𝓝 (3 / 2)) := by
  simpa using (tendsto_const_nhds (x := (3 : ℝ) / 2)).sub ((drift_limit.pow 2).const_mul 2)

theorem fixed_sq_limit :
    Tendsto (fun j : ℕ => 9 / 4 - drift (2 * j + 1) ^ 2) atTop (𝓝 (9 / 4)) := by
  simpa using (tendsto_const_nhds (x := (9 : ℝ) / 4)).sub (drift_limit.pow 2)

theorem free_limit :
    Tendsto (fun j : ℕ => √(3 / 2 - 2 * drift (2 * j + 1) ^ 2)) atTop (𝓝 (√6 / 2)) := by
  have h : √((3 : ℝ) / 2) = √6 / 2 := by
    refine (Real.sqrt_eq_iff_eq_sq (by norm_num) (by positivity)).mpr ?_
    rw [div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 6)]
    norm_num
  rw [← h]
  exact free_sq_limit.sqrt

theorem fixed_limit :
    Tendsto (fun j : ℕ => √(9 / 4 - drift (2 * j + 1) ^ 2)) atTop (𝓝 (3 / 2)) := by
  have h : √((9 : ℝ) / 4) = 3 / 2 := by
    refine (Real.sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)).mpr ?_
    norm_num
  rw [← h]
  exact fixed_sq_limit.sqrt

/-- Any strictly smaller radius fails on arbitrarily large odd examples. -/
theorem free_examples {R : ℝ} (hR : R < √6 / 2) (K : ℕ) :
    ∃ m : ℕ, K ≤ m ∧ Odd m ∧ Admissible (freeWalk m) ∧
      ∀ σ : Equiv.Perm (Fin (m + m + 2)),
        ∃ k, 0 < k ∧ k < m + m + 2 ∧ R < ‖partialSum (freeWalk m) σ k‖ := by
  obtain ⟨j, hj, ht⟩ :=
    ((eventually_ge_atTop K).and (free_limit.eventually (lt_mem_nhds hR))).exists
  have ho : Odd (2 * j + 1) := ⟨j, rfl⟩
  refine ⟨2 * j + 1, by omega, ho,
    ⟨fun i => (free_unit ho.pos i).le, free_total ho.pos⟩, ?_⟩
  intro σ
  obtain ⟨k, hk, hn, he⟩ := free_hit ho σ
  exact ⟨k, hk, hn, ht.trans_le ((Real.sqrt_le_left (norm_nonneg _)).mpr he)⟩

/-- The radius in the prescribed problem is forced only for orders
respecting the two specified, distinct labels. -/
theorem fixed_examples {R : ℝ} (hR : R < 3 / 2) (K : ℕ) :
    ∃ m : ℕ, K ≤ m ∧ Odd m ∧ Admissible (fixedWalk m) ∧ firstLabel m ≠ lastLabel m ∧
      ∀ σ : Equiv.Perm (Fin (m + m + 3)), AtEnds σ (firstLabel m) (lastLabel m) →
        ∃ k, 0 < k ∧ k < m + m + 3 ∧ R < ‖partialSum (fixedWalk m) σ k‖ := by
  obtain ⟨j, hj, ht⟩ :=
    ((eventually_ge_atTop K).and (fixed_limit.eventually (lt_mem_nhds hR))).exists
  have ho : Odd (2 * j + 1) := ⟨j, rfl⟩
  refine ⟨2 * j + 1, by omega, ho,
    ⟨fun i => (fixed_unit ho.pos i).le, fixed_total ho.pos⟩, (fixed_labels _).1, ?_⟩
  intro σ hσ
  obtain ⟨k, hk, hn, he⟩ := fixed_hit ho σ hσ
  exact ⟨k, hk, hn, ht.trans_le ((Real.sqrt_le_left (norm_nonneg _)).mpr he)⟩

end Parity

open Parity

/-- Every uniform free-order radius for finite closed walks in ℝ³ is at least √6/2. -/
theorem free_lower_bound {R : ℝ} (h : FreeBound R) : √6 / 2 ≤ R := by
  by_contra! hR
  obtain ⟨m, _, _, ha, hit⟩ := free_examples hR 0
  obtain ⟨σ, hσ⟩ := h _ (freeWalk m) ha
  obtain ⟨k, _, hk, hbad⟩ := hit σ
  exact hbad.not_ge (hσ k hk.le)

/-- Every uniform prescribed-ends radius in ℝ³ is at least 3/2. -/
theorem prescribed_lower_bound {R : ℝ} (h : PrescribedBound R) : 3 / 2 ≤ R := by
  by_contra! hR
  obtain ⟨m, _, _, ha, hne, hit⟩ := fixed_examples hR 0
  obtain ⟨σ, he, hσ⟩ := h _ (fixedWalk m) ha _ _ hne
  obtain ⟨k, _, hk, hbad⟩ := hit σ he
  exact hbad.not_ge (hσ k hk.le)

/-! ## The epsilon consequence, stated without the local definitions -/

/-- For every ε > 0 there are arbitrarily large odd examples of unit steps with
zero sum, such that every order passes a prefix sum longer than √6/2 - ε. -/
theorem free_epsilon {ε : ℝ} (hε : 0 < ε) (K : ℕ) :
    ∃ m : ℕ, K ≤ m ∧ Odd m ∧ ∃ w : Fin (m + m + 2) → EuclideanSpace ℝ (Fin 3),
      (∀ i, ‖w i‖ = 1) ∧ ∑ i, w i = 0 ∧
        ∀ σ : Equiv.Perm (Fin (m + m + 2)), ∃ k : ℕ, 0 < k ∧ k < m + m + 2 ∧
          √6 / 2 - ε < ‖∑ i : Fin (m + m + 2), if i.val < k then w (σ i) else 0‖ := by
  obtain ⟨m, hK, ho, ha, hit⟩ := free_examples (sub_lt_self (√6 / 2) hε) K
  exact ⟨m, hK, ho, freeWalk m, free_unit ho.pos, ha.2, hit⟩

/-- The same for two distinct prescribed labels f and l, in positions zero and
n-1. Orders with these ends exist, and each one exceeds 3/2 - ε. -/
theorem prescribed_epsilon {ε : ℝ} (hε : 0 < ε) (K : ℕ) :
    ∃ m : ℕ, K ≤ m ∧ Odd m ∧ ∃ (w : Fin (m + m + 3) → EuclideanSpace ℝ (Fin 3))
      (f l : Fin (m + m + 3)), (∀ i, ‖w i‖ = 1) ∧ ∑ i, w i = 0 ∧ f ≠ l ∧
        (∃ σ : Equiv.Perm (Fin (m + m + 3)),
          (σ.symm f).val = 0 ∧ (σ.symm l).val + 1 = m + m + 3) ∧
        ∀ σ : Equiv.Perm (Fin (m + m + 3)),
          (σ.symm f).val = 0 → (σ.symm l).val + 1 = m + m + 3 →
          ∃ k : ℕ, 0 < k ∧ k < m + m + 3 ∧
            3 / 2 - ε < ‖∑ i : Fin (m + m + 3), if i.val < k then w (σ i) else 0‖ := by
  obtain ⟨m, hK, ho, ha, hne, hit⟩ := fixed_examples (sub_lt_self (3 / 2 : ℝ) hε) K
  exact ⟨m, hK, ho, fixedWalk m, firstLabel m, lastLabel m, fixed_unit ho.pos, ha.2, hne,
    fixed_order m, fun σ hf hl => hit σ ⟨hf, hl⟩⟩


end Steps

end
