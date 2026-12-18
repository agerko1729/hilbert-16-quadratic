/-
Copyright (C) 2026 by Alex Gerko

Permission to use, copy, modify, and/or distribute this software for any purpose with or without fee is hereby granted.

THE SOFTWARE IS PROVIDED "AS IS" AND THE AUTHOR DISCLAIMS ALL WARRANTIES WITH REGARD TO THIS SOFTWARE INCLUDING ALL IMPLIED WARRANTIES OF MERCHANTABILITY AND FITNESS. IN NO EVENT SHALL THE AUTHOR BE LIABLE FOR ANY SPECIAL, DIRECT, INDIRECT, OR CONSEQUENTIAL DAMAGES OR ANY DAMAGES WHATSOEVER RESULTING FROM LOSS OF USE, DATA OR PROFITS, WHETHER IN AN ACTION OF CONTRACT, NEGLIGENCE OR OTHER TORTIOUS ACTION, ARISING OUT OF OR IN CONNECTION WITH THE USE OR PERFORMANCE OF THIS SOFTWARE.
-/
/- Logarithmic bounds on the two tails of an ordinary flight. -/
import FourCycles.Motion
import FourCycles.StableStation
open Set Filter FourCycles FourCycles.Excursion
open scoped Topology
noncomputable section
namespace ChamberFlightTail

variable {c d b a X M x y s W : ℝ} {F G : ℝ → ℝ}

def par (c : ℝ) := c*(1-c)
def Low (c : ℝ) := 0 < c ∧ c < 1/2
def tail (d : ℝ) := (1+d)^2/(d*(1-2*d))
def cost (d : ℝ) := tail d+1/par d
def rate (a x s W : ℝ) := (s^2-a*x*s+x*W)/(s*(x+s)^2)

theorem par_pos (h : Low d) : 0 < par d := mul_pos h.1 (by linarith only [h.2])
theorem par_le (d : ℝ) : par d ≤ 1/4 := by unfold par;linarith only [sq_nonneg (d-1/2)]
theorem tail_pos (h : Low d) : 0 < tail d := by
  have hd := h.1
  have hc : 0 < 1-2*d := by linarith only [h.2]
  unfold tail;positivity
theorem cost_pos (h : Low d) : 0 < cost d := add_pos (tail_pos h) (one_div_pos.mpr (par_pos h))

theorem out (h : Low d) (hx : 0 < x) (hs : 0 < s) (he : par d*x ≤ W) :
    1/s ≤ rate (-1) x s W/par d := by
  have hd := par_pos h
  have hu : 0 < 1-2*par d := by linarith only [par_le d]
  have hv : 0 < 1-par d := by linarith only [par_le d]
  unfold rate
  field_simp
  linarith only [mul_le_mul_of_nonneg_left he hx.le,
    mul_pos hu (mul_pos hx hs),mul_pos hv (sq_pos_of_pos hs)]

theorem back (h : Low d) (hx : 0 < x) (hs : 0 < s) (he : par d*x ≤ W) :
    1/s ≤ 1/(d*x)+tail d*rate 1 x s W := by
  have hd := h.1
  have hc : 0 < 1-2*d := by linarith only [h.2]
  have hn : 0 ≤ (d*x-s)^2*((1+d)^2*x+(1-2*d)*(2*x+d*x+s)) := by positivity
  have he' := mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ (1+d)^2*x^2)
  unfold par at he'
  have hc' : 0 < 1-d*2 := by linarith only [hc]
  unfold tail rate
  field_simp
  linarith only [hn,he']

theorem inc {V : ℝ → ℝ} (hxy : x ≤ y) (ht : ContinuousOn V (Icc x y))
    (h : ∀ b ∈ Ioo x y, ∃ t, HasDerivAt V t b ∧ 0 ≤ t) : V x ≤ V y := by
  apply monotoneOn_of_deriv_nonneg (convex_Icc _ _) ht _ _
    (left_mem_Icc.mpr hxy) (right_mem_Icc.mpr hxy) hxy
  · rw [interior_Icc]
    intro t hu
    obtain ⟨b,hb,_⟩ := h t hu
    exact hb.differentiableAt.differentiableWithinAt
  rw [interior_Icc]
  intro t hu
  obtain ⟨b,hb,hd⟩ := h t hu
  rwa [hb.deriv]


def gain (v : Leg 0 X a F) (x : ℝ) := x/(x+v.speed x)
def elapsed (v : Flight F) (x : ℝ) := v.p.clock x+v.n.clock x

theorem gainD (v : Leg 0 X a F) (hx : x ∈ Ioo 0 X) :
    HasDerivAt (gain v) (rate a x (v.speed x) (F x)) x := by
  have ht := hasDerivAt_id' x
  have hs := v.pos x hx
  have h := hx.1
  refine (ht.fun_div (ht.fun_add (v.speed_deriv hx)) (by positivity)).congr_deriv ?_
  unfold rate;field_simp;ring

theorem gainC (v : Leg 0 X a F) (hh : v.speed X=0) (hM : 0 < M) :
    ContinuousOn (gain v) (Icc M X) := by
  apply continuousOn_id.div (continuousOn_id.add (v.cont.mono (Icc_subset_Icc_left hM.le)))
  intro x hx
  have ha := hM.trans_le hx.1
  have hu : 0 ≤ v.speed x := by
    rcases hx.2.eq_or_lt with rfl|hx
    · rw [hh]
    exact (v.pos x ⟨ha,hx⟩).le
  exact (add_pos_of_pos_of_nonneg ha hu).ne'

theorem elapsedC (v : Flight F) : ContinuousOn (elapsed v) (Icc 0 v.h) := v.p.ctime.add v.n.ctime
theorem elapsedD (v : Flight F) (hx : x ∈ Ioo 0 v.h) :
    HasDerivAt (elapsed v) (1/v.p.speed x+1/v.n.speed x) x :=
  (v.p.time _ hx).fun_add (v.n.time _ hx)

theorem elapsed_nonneg (v : Flight F) (hx : x ∈ Icc 0 v.h) : 0 ≤ elapsed v x := by
  have ha : elapsed v 0=0 := by unfold elapsed;rw [v.p_zero,v.n_zero,add_zero]
  rw [←ha]
  apply inc hx.1 ((elapsedC v).mono (Icc_subset_Icc_right hx.2))
  intro t ht
  have hy : t ∈ Ioo 0 v.h := ⟨ht.1,ht.2.trans_le hx.2⟩
  have hp := v.p.pos t hy
  have hn := v.n.pos t hy
  exact ⟨_,elapsedD v hy,by positivity⟩


def budget (v : Flight G) (d x : ℝ) :=
  Real.log x/d+gain v.p x/par d+tail d*gain v.n x-elapsed v x
def Above (v : Flight G) (M d : ℝ) := ∀ x ∈ Ioo M v.h, par d*x ≤ G x
def Below (v : Flight F) (M c : ℝ) := ∀ x ∈ Ioo M v.h, F x < par c*x
theorem logC (hM : 0 < M) (t : ℝ) : ContinuousOn Real.log (Icc M t) :=
  fun _ hx => (Real.hasDerivAt_log (hM.trans_le hx.1).ne').continuousAt.continuousWithinAt

theorem allowance (v : Flight G) (hM : 0 < M) (h : Low d) (hX : M < v.h)
    (hv : Above v M d) : budget v d M ≤ budget v d v.h := by
  have hg := (gainC v.p v.p_rest hM).div_const (par d)
  have hy := (gainC v.n v.n_rest hM).const_mul (tail d)
  have ht := (elapsedC v).mono (Icc_subset_Icc_left hM.le)
  apply inc hX.le ((((logC hM v.h).div_const d).add hg).add hy |>.sub ht)
  intro x hx
  have hu := hM.trans hx.1
  have ht : x ∈ Ioo 0 v.h := ⟨hu,hx.2⟩
  have he := (Real.hasDerivAt_log hu.ne').div_const d
  have hh := (gainD v.p ht).div_const (par d)
  have hf := (gainD v.n ht).const_mul (tail d)
  refine ⟨_,((he.fun_add hh).fun_add hf).fun_sub (elapsedD v ht),?_⟩
  have ha := out h hu (v.p.pos x ht) (hv x hx)
  have hb := back h hu (v.n.pos x ht) (hv x hx)
  rw [show 1/(d*x)=x⁻¹/d by simp [div_eq_mul_inv,mul_inv_rev]] at hb
  linarith only [ha,hb]


theorem upper (v : Flight G) (hM : 0 < M) (h : Low d) (hX : M < v.h)
    (hv : Above v M d) :
    v.duration ≤ elapsed v M+Real.log (v.h/M)/d+cost d := by
  have he := allowance v hM h hX hv
  have hp : 0 < gain v.p M := div_pos hM (add_pos hM (v.p.pos _ ⟨hM,hX⟩))
  have hn : 0 < gain v.n M := div_pos hM (add_pos hM (v.n.pos _ ⟨hM,hX⟩))
  unfold budget at he
  rw [show gain v.p v.h=1 by rw [gain,v.p_rest,add_zero,div_self v.h_pos.ne'],
      show gain v.n v.h=1 by rw [gain,v.n_rest,add_zero,div_self v.h_pos.ne'],
      mul_one,show elapsed v v.h=v.duration from rfl] at he
  rw [Real.log_div v.h_pos.ne' hM.ne',sub_div,cost]
  linarith only [he,div_pos hp (par_pos h),mul_pos (tail_pos h) hn]


theorem speed (v : Flight F) (hM : 0 < M) (h : Low c)
    (hv : Below v M c) (hx : x ∈ Ioo M v.h) : v.n.speed x < c*x := by
  let A := fun x => c*x-v.n.speed x
  have hp : ContinuousOn A (Icc M v.h) :=
    (continuousOn_id.const_mul c).sub (v.n.cont.mono (Icc_subset_Icc_left hM.le))
  have he : 0 ≤ A v.h := by unfold A;rw [v.n_rest,sub_zero];exact (mul_pos h.1 v.h_pos).le
  apply sub_pos.mp (positive_before hp he ?_ x hx)
  intro t ht hh
  have ht' : t ∈ Ioo 0 v.h := ⟨hM.trans ht.1,ht.2⟩
  have hd : HasDerivAt A (c-(v.n.speed t-F t)/v.n.speed t) t := by
    simpa only [mul_one,one_mul] using!
      ((hasDerivAt_id' t).const_mul c).fun_sub (v.n.speed_deriv ht')
  rw [hd.deriv,sub_neg,lt_div_iff₀ (v.n.pos t ht')]
  have hc : 0 ≤ 1-c := by linarith only [h.2]
  have hz := hv t ht
  unfold par at hz
  linarith only [hz,mul_le_mul_of_nonneg_left (sub_nonpos.mp hh) hc]

theorem lower (v : Flight F) (hM : 0 < M) (h : Low c) (hX : M < v.h)
    (hv : Below v M c) : Real.log (v.h/M)/c ≤ v.duration := by
  let f := fun x => elapsed v x-Real.log x/c
  have he : f M ≤ f v.h := by
    apply inc hX.le (((elapsedC v).mono (Icc_subset_Icc_left hM.le)).sub ((logC hM v.h).div_const c))
    intro t ht
    have hm := hM.trans ht.1
    have hh : t ∈ Ioo 0 v.h := ⟨hm,ht.2⟩
    refine ⟨_,(elapsedD v hh).fun_sub ((Real.hasDerivAt_log hm.ne').div_const c),?_⟩
    have hu := one_div_lt_one_div_of_lt (v.n.pos t hh) (speed v hM h hv ht)
    rw [show 1/(c*t)=t⁻¹/c by simp [div_eq_mul_inv,mul_inv_rev]] at hu
    linarith only [hu,one_div_pos.mpr (v.p.pos t hh)]
  unfold f at he
  rw [Real.log_div v.h_pos.ne' hM.ne',sub_div,show v.duration=elapsed v v.h from rfl]
  linarith only [he,elapsed_nonneg v ⟨hM.le,hX.le⟩]


def timeCap (M L c d : ℝ) := M*Real.exp (c*d*(L+cost d)/(d-c))
def initial (v : Flight G) (M : ℝ) := elapsed v (min M v.h)

theorem time_cap (v : Flight F) (w : Flight G) (hc : Low c) (hd : Low d)
    (hcd : c<d) (hM : 0<M) (hv : Below v M c) (hw : Above w M d)
    (h : w.h ≤ v.h) (ho : v.duration ≤ w.duration) {L : ℝ} (hL : initial w M ≤ L) :
    v.h ≤ timeCap M L c d := by
  have hC := hc.1
  have hD := hd.1
  have hB := cost_pos hd
  have ht := sub_pos.mpr hcd
  have h₀ : 0 ≤ L := (elapsed_nonneg w ⟨le_min hM.le w.h_pos.le,min_le_right _ _⟩).trans hL
  unfold timeCap
  by_cases ha : v.h ≤ M
  · apply ha.trans
    exact le_mul_of_one_le_right hM.le (Real.one_le_exp_iff.mpr (by positivity))
  have he := lt_of_not_ge ha
  let R := Real.log (v.h/M)
  have hr : 0 < R := Real.log_pos ((one_lt_div hM).mpr he)
  have hh : w.duration ≤ L+R/d+cost d := by
    by_cases hb : w.h ≤ M
    · unfold initial at hL
      rw [min_eq_right hb] at hL
      change w.duration ≤ L at hL
      linarith only [hL,hB,div_pos hr hD]
    have hn := lt_of_not_ge hb
    unfold initial at hL
    rw [min_eq_left hn.le] at hL
    have hq := Real.log_le_log (div_pos w.h_pos hM) (div_le_div_of_nonneg_right h hM.le)
    linarith only [upper w hM hd hn hw,hL,div_le_div_of_nonneg_right hq hD.le]
  have hs : R/c ≤ L+R/d+cost d := (lower v hM hc he hv).trans (ho.trans hh)
  have hd' : R ≤ c*d*(L+cost d)/(d-c) := by
    field_simp at hs ⊢
    linarith only [hs]
  have ht' := (Real.log_le_iff_le_exp (div_pos v.h_pos hM)).mp hd'
  linarith only [(div_le_iff₀ hM).mp ht']

end ChamberFlightTail
