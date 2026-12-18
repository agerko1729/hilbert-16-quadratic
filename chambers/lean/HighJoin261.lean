import HighExit261

/-! A corridor at small positive height from the positive
double-root case to the negative one. -/
open Set
noncomputable section
namespace Chambers.Chart.Pair.Data
variable (a : Data) {s t : ℝ}

def travel (s : ℝ) := a.W+a.A+s
def stop (s : ℝ) := a.shift (a.travel s)

structure Corridor (s : ℝ) : Prop where
  gap : 0 < s
  bound : s < a.A
  order : a.A < a.B
  before : a.W < a.B
  time : 0 < a.travel s
  head : a.l*a.h < s^2
  tail : 4*a.k*(a.A+a.B)*a.A*(s^2+a.h) < a.d^2
  finish : (a.stop s).Narrow

theorem channel (h : a.Good) (hg : a.Corridor s) (ht : t ∈ Ioc 0 (a.travel s)) :
    Blocked (a.shift t).F a.L := by
  let b := a.shift t
  have hb : b.Good := a.shifted t h ht.1.le
  have hz : b.W < b.B := by change a.W-t<a.B;linarith only [hg.before,ht.1]
  have hp : b.A < b.B := hg.order
  have hq : 0 < 4*b.k*(b.A+b.B)*b.A := by have := hb.A;have := hb.B;have := zero_lt_one.trans hb.k;positivity
  rcases le_total (b.A+b.W) s with hl|hl
  · have hr : -s ≤ b.A+b.W := by
      have he := ht.2;unfold travel at he;change -s ≤ a.A+(a.W-t);linarith only [he]
    have hw : b.S (-b.A) ≤ s^2+b.h := by
      unfold S
      linarith only [mul_nonneg (sub_nonneg.mpr hl) (sub_nonneg.mpr hr)]
    apply nodal
    apply b.nodeL hb
    exact (mul_le_mul_of_nonneg_left hw hq.le).trans hg.tail.le
  have hu : -b.A < b.W := by linarith only [hl,hg.gap]
  have hr : 0 < b.k := zero_lt_one.trans hb.k
  have hn : b.A ≤ b.n := by
    unfold n
    linarith only [mul_pos hr (sub_pos.mpr hp),mul_pos hr (sub_pos.mpr hu)]
  have hj : b.A ≤ b.n-b.l*b.W := by
    unfold n l
    linarith only [mul_pos hr hb.A,mul_pos (sub_pos.mpr hb.k) hb.B,hz]
  have hh : b.l*b.h ≤ s^2 := hg.head.le
  apply b.capped hb
  refine ⟨hb.A.trans_le hn,hu,?_,?_⟩
  · have hs : s ≤ b.A := hg.bound.le
    linarith only [hh,mul_le_mul (hs.trans hj) hl hg.gap.le (hb.A.le.trans hj)]
  have hi := pow_le_pow_left₀ hg.gap.le hl 2
  linarith only [mul_le_mul_of_nonneg_left hh hb.A.le,mul_le_mul hn hi (sq_nonneg _) (hb.A.le.trans hn)]

theorem corridor_end (h : a.Good) (hg : a.Corridor s) (hf : Free a.F) :
    ∃ f, Nonfocal f ∧ JoinedIn U a.F f := by
  have ht (t : ℝ) (ht : t ∈ Ioc 0 (a.travel s)) := a.channel h hg ht
  have hb := a.slide_free h hf hg.time.le ht
  have hj := a.slide h hf hg.time.le ht
  obtain ⟨f,hf,hk⟩ := (a.stop s).path_end (a.shifted _ h hg.time.le) hg.finish hb
  exact ⟨f,hf,hj.trans hk⟩

theorem narrow_flat (hk : 1 < a.k) (hA : 0 < a.A) (hB : 0 < a.B) (hh : a.h = 0)
    (hW : a.W < -a.A) : a.Narrow := by
  have hs : 0 < a.sigma := by unfold sigma rad;linarith only [hW]
  refine ⟨hs,?_,?_⟩
  · unfold bend;rw [hh];linarith only [mul_pos hB hs]
  have he : a.S (-a.A) = a.sigma^2 := by unfold S sigma rad;rw [hh];ring
  have hr : 0 < a.k*(a.A+a.B)-a.A := by
    linarith only [mul_pos (sub_pos.mpr hk) (add_pos hA hB),hB]
  unfold target bend;rw [he,hh]
  linarith only [mul_pos (sq_pos_of_pos hr) (sq_pos_of_pos hs)]

theorem corridor_flat (hk : 1 < a.k) (hA : 0 < a.A) (hB : 0 < a.B) (hh : a.h = 0)
    (hd : 0 < a.d) (hD : 0 < a.D) (hW : 0 < a.W) : ∃ s, a.Corridor s := by
  have hv : 0 < (a.k+1)*(a.B-a.A)-2*a.k*a.W := by
    apply pos_of_mul_pos_right _ (add_pos hA hB).le
    unfold D at hD;linarith only [hD,hd]
  have ha : a.A < a.B := by
    apply sub_pos.mp (pos_of_mul_pos_right (a:=a.k+1) _ (by linarith only [hk]))
    linarith only [hv,mul_pos (zero_lt_one.trans hk) hW]
  have hb : a.W < a.B := by
    apply sub_pos.mp (pos_of_mul_pos_right (a:=2*a.k) _ (by linarith only [hk]))
    linarith only [hv,mul_pos (sub_pos.mpr hk) hB,mul_pos (zero_lt_one.trans hk) hA,hA]
  let r := 4*a.k*(a.A+a.B)*a.A
  have hr : 0 < r := by unfold r;have := zero_lt_one.trans hk;positivity
  obtain ⟨s,hs,hs'⟩ := exists_between (lt_min hA (div_pos hd (Real.sqrt_pos.mpr hr)))
  refine ⟨s,hs,(lt_min_iff.mp hs').1,ha,hb,by unfold travel;positivity,?_,?_,?_⟩
  · rw [hh,mul_zero];exact sq_pos_of_pos hs
  · have he := (lt_div_iff₀ (Real.sqrt_pos.mpr hr)).mp (lt_min_iff.mp hs').2
    have h := pow_lt_pow_left₀ he (mul_pos hs (Real.sqrt_pos.mpr hr)).le (by norm_num : 2 ≠ 0)
    rw [mul_pow,Real.sq_sqrt hr.le] at h
    rw [hh,add_zero];change r*s^2 < _;linarith only [h]
  exact (a.stop s).narrow_flat hk hA hB hh (by change a.W-(a.W+a.A+s) < -a.A;linarith only [hs])

end Chambers.Chart.Pair.Data
