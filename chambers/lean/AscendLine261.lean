/-
Copyright (C) 2026 by Alex Gerko

Permission to use, copy, modify, and/or distribute this software for any purpose with or without fee is hereby granted.

THE SOFTWARE IS PROVIDED "AS IS" AND THE AUTHOR DISCLAIMS ALL WARRANTIES WITH REGARD TO THIS SOFTWARE INCLUDING ALL IMPLIED WARRANTIES OF MERCHANTABILITY AND FITNESS. IN NO EVENT SHALL THE AUTHOR BE LIABLE FOR ANY SPECIAL, DIRECT, INDIRECT, OR CONSEQUENTIAL DAMAGES OR ANY DAMAGES WHATSOEVER RESULTING FROM LOSS OF USE, DATA OR PROFITS, WHETHER IN AN ACTION OF CONTRACT, NEGLIGENCE OR OTHER TORTIOUS ACTION, ARISING OUT OF OR IN CONNECTION WITH THE USE OR PERFORMANCE OF THIS SOFTWARE.
-/
import FourCycles.AfterCrossing
import FourCycles.DoubleGraph
import FourCycles.OrderedFour

/-!
Invariant line case needed in the larger-source transfer. The two slopes
are strictly separated by a constant on the full range of the turns.
We extract ordinary flights from the specified physical orbit. The
pullbacks and damping clock follow the construction of DoubleGraph.lean
in agerko1729/hilbert-16-quadratic at
6d37592575d94f88fe62dfdfc4c5bff25506a7fd.
-/
namespace ChamberLine
open Set FourCycles Perko.Chart DoubleParams Excursion
noncomputable section

variable {c : Perko.Chart}

structure Data (c : Perko.Chart) where
  g : c.g = 0
  B : c.B < 0
  q : 0 < c.q
  k : c.q < 1
  M : ℝ
  mp : 0 < M
  d : c.d = -c.B*M
  rm : c.R M < 0

namespace Data
variable (a : Data c)

def S (_ : Data c) (z : ℝ) := Real.exp (-c.q*Real.log z)
def V (z : ℝ) := -c.B*a.S z*(z/(1-c.q)+a.M/c.q)
def F (z : ℝ) := a.V z - a.V a.M
def H := c.R a.M / (c.B*a.M)
def E := (c.e+c.C*a.M-c.C*(1-c.q)*a.M/c.q)/c.B - a.H
def γ (_ : Data c) := -(1-c.q)*c.C/c.B^2
def Q (z : ℝ) := a.S z*(a.E + a.H*z/(z-a.M))
def W (z : ℝ) := a.γ*a.V z+a.Q z

private theorem sp (z : ℝ) : 0 < a.S z := Real.exp_pos _
private theorem hp : 0 < a.H := div_pos_of_neg_of_neg a.rm (mul_neg_of_neg_of_pos a.B a.mp)
private theorem damp (z : ℝ) : c.damping z = c.B*(z-a.M) := by
  simp only [damping,a.d,a.g,mul_zero,zero_div,sub_zero]
  ring
include a in
private theorem Rform (z : ℝ) : c.R z = c.C*z^2+c.e*z+c.j := by
  simp [Perko.Chart.R,Perko.Chart.field,Poly.eval,a.g]

private theorem sd {z : ℝ} (hz : 0 < z) : HasDerivAt a.S (-(a.S z*c.q)/z) z := by
  refine (((Real.hasDerivAt_log hz.ne').const_mul (-c.q)).exp).congr_deriv ?_
  unfold S
  ring

private theorem vd {z : ℝ} (hz : 0 < z) : HasDerivAt a.V (-c.damping z*a.S z/z) z := by
  have hq := a.q.ne'
  have hk := (sub_pos.mpr a.k).ne'
  refine (((a.sd hz).const_mul (-c.B)).mul
    (((hasDerivAt_id' z).div_const (1-c.q)).add_const (a.M/c.q))).congr_deriv ?_
  rw [a.damp z]
  field_simp
  ring
private theorem fd {z : ℝ} (hz : 0 < z) : HasDerivAt a.F (-c.damping z*a.S z/z) z :=
  (a.vd hz).sub_const _
private theorem qd {z : ℝ} (hz : 0 < z) (h : z ≠ a.M) :
    HasDerivAt a.Q
      (-a.S z*(c.q*a.E/z + a.H*(c.q*z+(1-c.q)*a.M)/(z-a.M)^2)) z := by
  have h' := sub_ne_zero.mpr h
  refine ((a.sd hz).mul ((((hasDerivAt_id' z).const_mul a.H).div
    ((hasDerivAt_id' z).sub_const a.M) h').const_add a.E)).congr_deriv ?_
  dsimp only [Pi.div_apply]
  field_simp
  ring
private theorem qneg {z : ℝ} (hz : 0 < z) (h : z ≠ a.M) (he : 0 < a.E) :
    deriv a.Q z < 0 := by
  rw [(a.qd hz h).deriv]
  have := a.hp
  have := a.q
  have := sub_pos.mpr a.k
  have := a.mp
  have := sq_pos_of_ne_zero (sub_ne_zero.mpr h)
  exact mul_neg_of_neg_of_pos (neg_neg_of_pos (a.sp z)) (by positivity)

private theorem wform {z : ℝ} (h : z ≠ a.M) :
    a.W z = a.S z*c.R z/c.damping z := by
  have hq := a.q.ne'
  have hk := (sub_pos.mpr a.k).ne'
  have hb := a.B.ne
  have hm := a.mp.ne'
  have hn := sub_ne_zero.mpr h
  rw [a.damp, W,γ,V,Q,E,H,Rform a,Rform a]
  field_simp
  ring

/-- Equal forces at equal heights require a strictly positive residual coefficient. -/
theorem residual_pos {l n : ℝ} (hl : 0 < l) (hlm : l < a.M) (hn : a.M < n)
    (hv : a.F l = a.F n) (hw : a.W l = a.W n) : 0 < a.E := by
  have hS : a.S n < a.S l := Real.exp_lt_exp.mpr
    (mul_lt_mul_of_neg_left (Real.log_lt_log hl (hlm.trans hn)) (neg_neg_of_pos a.q))
  have hV : a.V l = a.V n := sub_left_inj.mp hv
  rw [W,W,hV,add_right_inj] at hw
  have hn' := a.mp.trans hn
  have hu := mul_neg_of_pos_of_neg (a.sp l)
    (div_neg_of_pos_of_neg (mul_pos a.hp hl) (sub_neg.mpr hlm))
  have hv' := mul_pos (a.sp n) (div_pos (mul_pos a.hp hn') (sub_pos.mpr hn))
  by_contra! ht
  unfold Q at hw
  linarith only [hu,hv',hw,mul_le_mul_of_nonpos_right hS.le ht]

private theorem damp_pos {z : ℝ} (h : z < a.M) : 0 < c.damping z := by
  rw [a.damp]; exact mul_pos_of_neg_of_neg a.B (sub_neg.mpr h)
private theorem damp_neg {z : ℝ} (h : a.M < z) : c.damping z < 0 := by
  rw [a.damp]; exact mul_neg_of_neg_of_pos a.B (sub_pos.mpr h)
private theorem damp_ne {z : ℝ} (h : z ≠ a.M) : c.damping z ≠ 0 := by
  rw [a.damp]; exact mul_ne_zero a.B.ne (sub_ne_zero.mpr h)

private theorem Fc {x z : ℝ} (hx : 0 < x) : ContinuousOn a.F (Icc x z) :=
  fun _ ht => (a.fd (hx.trans_le ht.1)).continuousAt.continuousWithinAt

private theorem dec {x : ℝ} (hx : 0 < x) : StrictAntiOn a.F (Icc x a.M) := by
  apply strictAntiOn_of_deriv_neg (convex_Icc _ _) (a.Fc hx)
  rw [interior_Icc]; intro t ht
  have hh := hx.trans ht.1
  rw [(a.fd hh).deriv]
  exact div_neg_of_neg_of_pos
    (mul_neg_of_neg_of_pos (neg_neg_of_pos (a.damp_pos ht.2)) (a.sp t)) hh

private theorem inc (x : ℝ) : StrictMonoOn a.F (Icc a.M x) := by
  apply strictMonoOn_of_deriv_pos (convex_Icc _ _) (a.Fc a.mp)
  rw [interior_Icc]; intro t ht
  have hh := a.mp.trans ht.1
  rw [(a.fd hh).deriv]
  exact div_pos (mul_pos (neg_pos.mpr (a.damp_neg ht.1)) (a.sp t)) hh

private theorem middle : a.F a.M = 0 := sub_self _

structure Wing (l n z : ℝ) where
  Y : ℝ → ℝ
  p : 0 < a.F z
  map : MapsTo Y (Icc 0 (a.F z)) (Icc l n)
  mid : MapsTo Y (Ioo 0 (a.F z)) (Ioo l n)
  near : Y 0 = a.M
  far : Y (a.F z) = z
  cts : ContinuousOn Y (Icc 0 (a.F z))
  eqn : ∀ t ∈ Ioc 0 (a.F z), a.F (Y t) = t
  dif : ∀ t ∈ Ioc 0 (a.F z), HasDerivAt Y (-c.damping (Y t)*a.S (Y t)/Y t)⁻¹ t

variable {l n z : ℝ}

private theorem lower (hl : 0 < l) (hlm : l < a.M) (hmn : a.M < n) :
    ∃ w : a.Wing l n l, ∀ t ∈ Ioc 0 (a.F l), w.Y t < a.M := by
  let x := l/2
  have hx : 0 < x := half_pos hl
  have hxl : x < l := half_lt_self hl
  have hxm := (hxl.trans hlm).le
  have hr := a.dec hx
  have hr' : l ∈ Icc x a.M := ⟨hxl.le,hlm.le⟩
  have hm : a.M ∈ Icc x a.M := ⟨hxm,le_rfl⟩
  have hp : 0 < a.F l := a.middle ▸ hr hr' hm hlm
  have he := hr ⟨le_rfl,hxm⟩ hr' hxl
  obtain ⟨v⟩ := Pullback.of_anti hxm (a.Fc hx) hr rfl a.middle
  have hu {t} (ht : t ∈ Ioc 0 (a.F l)) : t ∈ Ioo 0 (a.F x) :=
    ⟨ht.1,ht.2.trans_lt he⟩
  have hmap : MapsTo v.x (Icc 0 (a.F l)) (Icc l n) := by
    intro t ht
    have hi := Icc_subset_Icc_right he.le ht
    have hh := v.closed hi
    refine ⟨?_,hh.2.trans hmn.le⟩
    by_contra! ha
    have hc := hr hh hr' ha
    rw [v.right _ hi] at hc
    exact hc.not_ge ht.2
  have hmid : MapsTo v.x (Ioo 0 (a.F l)) (Ioo l n) := by
    intro t ht
    have hi := hu ⟨ht.1,ht.2.le⟩
    refine ⟨(hmap (Ioo_subset_Icc_self ht)).1.lt_of_ne ?_, (v.interior hi).2.trans hmn⟩
    intro hf
    exact ht.2.ne' ((congrArg a.F hf).trans (v.right _ (Ioo_subset_Icc_self hi)))
  have hz : v.x 0 = a.M := (congrArg v.x a.middle.symm).trans (v.left _ hm)
  refine ⟨⟨v.x,hp,hmap,hmid,hz,v.left _ hr',v.cont.mono (Icc_subset_Icc_right he.le),
    fun t ht => v.right t (Ioo_subset_Icc_self (hu ht)),?_⟩,fun _ ht => (v.interior (hu ht)).2⟩
  intro t ht
  have hw := v.interior (hu ht)
  have hy := hx.trans hw.1
  exact v.deriv (hu ht) (a.fd hy)
    (div_ne_zero (mul_ne_zero (neg_ne_zero.mpr (a.damp_ne hw.2.ne)) (a.sp _).ne') hy.ne')

private theorem upper (hlm : l < a.M) (hmn : a.M < n) :
    ∃ w : a.Wing l n n, ∀ t ∈ Ioc 0 (a.F n), a.M < w.Y t := by
  let x := n+1
  have hnx : n < x := lt_add_one _
  have hmx := (hmn.trans hnx).le
  have hr := a.inc x
  have hr' : n ∈ Icc a.M x := ⟨hmn.le,hnx.le⟩
  have hm : a.M ∈ Icc a.M x := ⟨le_rfl,hmx⟩
  have hp : 0 < a.F n := a.middle ▸ hr hm hr' hmn
  have he := hr hr' ⟨hmx,le_rfl⟩ hnx
  obtain ⟨v⟩ := Pullback.of_mono hmx (a.Fc a.mp) hr a.middle rfl
  have hu {t} (ht : t ∈ Ioc 0 (a.F n)) : t ∈ Ioo 0 (a.F x) :=
    ⟨ht.1,ht.2.trans_lt he⟩
  have hmap : MapsTo v.x (Icc 0 (a.F n)) (Icc l n) := by
    intro t ht
    have hi := Icc_subset_Icc_right he.le ht
    have hh := v.closed hi
    refine ⟨hlm.le.trans hh.1,?_⟩
    by_contra! ha
    have hc := hr hr' hh ha
    rw [v.right _ hi] at hc
    exact hc.not_ge ht.2
  have hmid : MapsTo v.x (Ioo 0 (a.F n)) (Ioo l n) := by
    intro t ht
    have hi := hu ⟨ht.1,ht.2.le⟩
    refine ⟨hlm.trans (v.interior hi).1, (hmap (Ioo_subset_Icc_self ht)).2.lt_of_ne ?_⟩
    intro hf
    exact ht.2.ne' ((congrArg a.F hf.symm).trans (v.right _ (Ioo_subset_Icc_self hi)))
  have hz : v.x 0 = a.M := (congrArg v.x a.middle.symm).trans (v.left _ hm)
  refine ⟨⟨v.x,hp,hmap,hmid,hz,v.left _ hr',v.cont.mono (Icc_subset_Icc_right he.le),
    fun t ht => v.right t (Ioo_subset_Icc_self (hu ht)),?_⟩,fun _ ht => (v.interior (hu ht)).1⟩
  intro t ht
  have hw := v.interior (hu ht)
  have hy := a.mp.trans hw.1
  exact v.deriv (hu ht) (a.fd hy)
    (div_ne_zero (mul_ne_zero (neg_ne_zero.mpr (a.damp_ne hw.1.ne')) (a.sp _).ne') hy.ne')

namespace Wing
variable {a} (w : a.Wing l n z)

private theorem nz {t : ℝ} (ht : t ∈ Ioc 0 (a.F z)) : w.Y t ≠ a.M := by
  intro h
  have he := w.eqn t ht
  rw [h,a.middle] at he
  exact ht.1.ne he

private theorem slope (hl : 0 < l) {t : ℝ} (ht : t ∈ Ioc 0 (a.F z)) :
    HasDerivAt (a.W ∘ w.Y) (a.γ + deriv a.Q (w.Y t)*deriv w.Y t) t := by
  have h := w.nz ht
  have hp := hl.trans_le (w.map ⟨ht.1.le,ht.2⟩).1
  have hv := a.vd hp
  have hy := w.dif t ht
  have hq := (a.qd hp h).differentiableAt.hasDerivAt
  refine (((hv.const_mul a.γ).add hq).comp t hy).congr_deriv ?_
  rw [hy.deriv]
  have hd := a.damp_ne h
  have hs := (a.sp (w.Y t)).ne'
  field_simp
  ring

end Wing

variable (L : Loop c.field)

private def clock (t₀ t : ℝ) :=
  (∫ s in t₀..t, c.field.trace (L.z s)) - (1+2*c.q)*u L t

private theorem clock_deriv (t₀ t : ℝ) :
    HasDerivAt (clock L t₀) (c.damping (y L t)) t := by
  have hc : Continuous (fun t => c.field.trace (L.z t)) := by
    have := L.continuous
    unfold Field.trace Poly.dx Poly.dy
    fun_prop
  refine ((hc.integral_hasStrictDerivAt t₀ t).hasDerivAt.sub
    ((u_velocity L t).const_mul (1+2*c.q))).congr_deriv ?_
  rw [trace_eq,(u_velocity L t).deriv]
  ring

structure Arc (l n σ : ℝ) where
  T : ℝ → ℝ
  unit : σ^2 = 1
  cts : ContinuousOn T (Icc l n)
  height : ∀ t ∈ Icc l n, y L (T t) = t
  sign : ∀ t ∈ Ioo l n, 0 < σ*scaled L (T t)
  dif : ∀ t ∈ Ioo l n, HasDerivAt T (a.S t/(t*scaled L (T t))) t
  low : scaled L (T l) = 0
  high : scaled L (T n) = 0

private theorem arc {x z σ : ℝ} (hl : 0 < l) (i : Pullback (y L) x z l n)
    (hσ : σ^2 = 1) (hs : ∀ t ∈ Ioo x z, 0 < σ*scaled L t)
    (hv : scaled L (i.x l) = 0) (hw : scaled L (i.x n) = 0) :
    ∃ j : a.Arc L l n σ, j.T = i.x := by
  refine ⟨⟨i.x,hσ,i.cont,i.right,fun t ht => hs _ (i.interior ht),?_,hv,hw⟩,rfl⟩
  intro t ht
  have he := i.right t (Ioo_subset_Icc_self ht)
  have hn := right_ne_zero_of_mul (hs _ (i.interior ht)).ne'
  have hy := (hl.trans ht.1).ne'
  have hn' := right_ne_zero_of_mul (show a.S (y L (i.x t))*v L (i.x t) ≠ 0 from hn)
  refine (i.deriv ht (y_velocity L (i.x t))
    (mul_ne_zero (he.symm ▸ hy) hn')).congr_deriv ?_
  change _ = a.S t/(t*(a.S (y L (i.x t))*v L (i.x t)))
  rw [he]
  have hb := (a.sp t).ne'
  field_simp

namespace Wing
variable {a L} {σ : ℝ} (w : a.Wing l n z) (i : a.Arc L l n σ)

private def T := i.T ∘ w.Y
private def speed (t : ℝ) := σ * scaled L (w.T i t)
private def elapsed (t₀ t : ℝ) := -σ*(clock L t₀ (w.T i t)-clock L t₀ (i.T a.M))

private theorem td (hl : 0 < l) {t : ℝ} (ht : t ∈ Ioo 0 (a.F z)) :
    HasDerivAt (w.T i) (-1/(c.damping (w.Y t)*scaled L (w.T i t))) t := by
  have hh := w.mid ht
  have h := Ioo_subset_Ioc_self ht
  have hn := a.damp_ne (w.nz h)
  have hv := right_ne_zero_of_mul (i.sign _ hh).ne'
  have hz := (hl.trans hh.1).ne'
  have hs := (a.sp (w.Y t)).ne'
  refine ((i.dif _ hh).comp t (w.dif t h)).congr_deriv ?_
  simp only [T,Function.comp_apply]
  field_simp

private def leg (hl : 0 < l) (t₀ ε : ℝ) (he : ε = -σ) :
    Leg 0 (a.F z) ε (a.W ∘ w.Y) where
  speed := w.speed i
  clock := w.elapsed i t₀
  cont := by
    have hc : Continuous (scaled L) :=
      continuous_iff_continuousAt.mpr fun t => (scaled_velocity L t).continuousAt
    exact continuousOn_const.mul (hc.comp_continuousOn (i.cts.comp w.cts w.map))
  ctime := by
    have hc : Continuous (clock L t₀) :=
      continuous_iff_continuousAt.mpr fun t => (clock_deriv L t₀ t).continuousAt
    exact continuousOn_const.mul
      ((hc.comp_continuousOn (i.cts.comp w.cts w.map)).sub continuousOn_const)
  pos := fun _ ht => i.sign _ (w.mid ht)
  energy := by
    intro t ht
    have h := w.nz (Ioo_subset_Ioc_self ht)
    have hd := a.damp_ne h
    have hy : y L (w.T i t) = w.Y t := i.height _ (Ioo_subset_Icc_self (w.mid ht))
    have hv := (scaled_velocity L (w.T i t)).comp t (w.td i hl ht)
    have hn : scaled L (w.T i t) ≠ 0 := right_ne_zero_of_mul (i.sign _ (w.mid ht)).ne'
    refine ((((hv.const_mul σ).pow 2).div_const 2)).congr_deriv ?_
    simp only [Function.comp_apply,u,hy,he,speed]
    rw [a.wform h]
    unfold S
    field_simp
    ring_nf
    rw [i.unit]
    ring
  time := by
    intro t ht
    have hd := a.damp_ne (w.nz (Ioo_subset_Ioc_self ht))
    have hy : y L (w.T i t) = w.Y t := i.height _ (Ioo_subset_Icc_self (w.mid ht))
    have hv := (clock_deriv L t₀ (w.T i t)).comp t (w.td i hl ht)
    have hn : scaled L (w.T i t) ≠ 0 := right_ne_zero_of_mul (i.sign _ (w.mid ht)).ne'
    have hs : σ ≠ 0 := left_ne_zero_of_mul (i.sign _ (w.mid ht)).ne'
    refine ((hv.sub_const (clock L t₀ (i.T a.M))).const_mul (-σ)).congr_deriv ?_
    rw [hy,speed]
    field_simp
    nlinarith only [i.unit]

end Wing

private def flight {a : Data c} {L : Loop c.field}
    (w : a.Wing l n z) (i : a.Arc L l n 1) (j : a.Arc L l n (-1))
    (t₀ : ℝ) (hl : 0 < l) (hm : a.M ∈ Ioo l n) (hz : z=l ∨ z=n) :
    Flight (a.W ∘ w.Y) where
  h := a.F z
  h_pos := w.p
  p := w.leg i hl t₀ (-1) rfl
  n := w.leg j hl t₀ 1 (by norm_num)
  p_zero := by simp [Wing.leg,Wing.elapsed,Wing.T,w.near]
  n_zero := by simp [Wing.leg,Wing.elapsed,Wing.T,w.near]
  p_rest := by
    change 1*scaled L (i.T (w.Y (a.F z))) = 0
    rw [w.far,one_mul]
    rcases hz with rfl|rfl
    · exact i.low
    exact i.high
  n_rest := by
    change (-1)*scaled L (j.T (w.Y (a.F z))) = 0
    rw [w.far]
    rcases hz with rfl|rfl
    · rw [j.low,mul_zero]
    rw [j.high,mul_zero]
  p_pos := by
    change 0 < 1*scaled L (i.T (w.Y 0))
    rw [w.near]; exact i.sign _ hm
  n_pos := by
    change 0 < (-1)*scaled L (j.T (w.Y 0))
    rw [w.near]; exact j.sign _ hm
  continuous := fun _ ht => (w.slope hl ht).continuousAt.continuousWithinAt

private theorem paired (i : a.Arc L l n 1) (j : a.Arc L l n (-1))
    (t₀ : ℝ) (hl : 0 < l) (hm : a.M ∈ Ioo l n)
    (hR : ∀ t ∈ Ioc a.M n, c.R t < 0) :
    clock L t₀ (j.T l)-clock L t₀ (i.T l) < clock L t₀ (j.T n)-clock L t₀ (i.T n) := by
  obtain ⟨w,hw⟩ := a.upper hm.1 hm.2
  obtain ⟨v,hv⟩ := a.lower hl hm.1 hm.2
  let ext := flight w i j t₀ hl hm (.inr rfl)
  let int := flight v i j t₀ hl hm (.inl rfl)
  have he : ext.Match int := by
    simp only [Flight.Match,ext,int,flight,Wing.leg,Wing.speed,Wing.T,Function.comp_apply,
      w.near,v.near,and_self,eq_self]
  obtain ⟨t,ht,hW⟩ := he.equal_force
  have ht₁ : t ∈ Ioc 0 (a.F l) := ⟨ht.1,(ht.2.trans_le (min_le_right _ _)).le⟩
  have ht₂ : t ∈ Ioc 0 (a.F n) := ⟨ht.1,(ht.2.trans_le (min_le_left _ _)).le⟩
  have hE := a.residual_pos (hl.trans_le (v.map ⟨ht₁.1.le,ht₁.2⟩).1)
    (hv _ ht₁) (hw _ ht₂) ((v.eqn _ ht₁).trans (w.eqn _ ht₂).symm) hW.symm
  have hd : ∀ x ∈ Ioc 0 ext.h, ∀ y ∈ Ioc 0 int.h,
      deriv (a.W ∘ w.Y) x < deriv (a.W ∘ v.Y) y := by
    intro x hx y hy
    have h₁ := hw _ hx
    have h₂ := hv _ hy
    have hx' := a.mp.trans h₁
    have hy' := hl.trans_le (v.map ⟨hy.1.le,hy.2⟩).1
    have hq₁ := a.qneg hx' h₁.ne' hE
    have hq₂ := a.qneg hy' h₂.ne hE
    have hxv : 0 < deriv w.Y x := by
      rw [(w.dif x hx).deriv]
      exact inv_pos.mpr (div_pos (mul_pos (neg_pos.mpr (a.damp_neg h₁)) (a.sp _)) hx')
    have hyv : deriv v.Y y < 0 := by
      rw [(v.dif y hy).deriv]
      exact inv_neg''.mpr (div_neg_of_neg_of_pos
        (mul_neg_of_neg_of_pos (neg_neg_of_pos (a.damp_pos h₂)) (a.sp _)) hy')
    rw [(w.slope hl hx).deriv,(v.slope hl hy).deriv]
    linarith only [mul_neg_of_neg_of_pos hq₁ hxv,mul_pos_of_neg_of_neg hq₂ hyv]
  have comp : AfterCrossing ext int := by
    refine ⟨⟨fun _ ht => (w.slope hl ht).differentiableAt,
      fun _ ht => (v.slope hl ht).differentiableAt,?_⟩,?_,?_⟩
    · exact fun x hx _ => hd x ⟨hx.1,hx.2.trans (min_le_left _ _)⟩
        x ⟨hx.1,hx.2.trans (min_le_right _ _)⟩
    · intro x hx
      have hh := hw _ hx
      rw [Function.comp_apply,a.wform hh.ne']
      exact div_pos_of_neg_of_neg (mul_neg_of_pos_of_neg (a.sp _)
        (hR _ ⟨hh,(w.map ⟨hx.1.le,hx.2⟩).2⟩)) (a.damp_neg hh)
    · exact fun x hx _ => .inr (fun s hs t ht _ _ =>
        hd t ⟨hx.1.trans_le ht.1,ht.2⟩ s ⟨hx.1.trans_le hs.1,hs.2⟩)
  have hd' := comp.duration_order he
  simp only [ext,int,flight,Flight.duration,Wing.leg,Wing.elapsed,Wing.T,
    Function.comp_apply,w.far,v.far] at hd'
  linarith only [hd']

end Data

variable (L : Loop c.field) (s : frame.Span L)

private theorem velocity (t : ℝ) : (c.field.eval (L.z t)).2 = y L t*v L t := by
  have h : HasDerivAt (y L) (c.field.eval (L.z t)).2 t := (L.ode t).snd
  exact h.unique (y_velocity L t)

private theorem up (hy : ∀ t, 0 < y L t) {t : ℝ} (ht : t ∈ Ioo s.a s.b) :
    0 < scaled L t := by
  have he := s.up t ht
  rw [height,velocity] at he
  exact mul_pos (Real.exp_pos _) (pos_of_mul_pos_right he (hy t).le)

private theorem down (hy : ∀ t, 0 < y L t) {t : ℝ} (ht : t ∈ Ioo s.b s.c) :
    scaled L t < 0 := by
  have he := s.down t ht
  rw [height,velocity] at he
  exact mul_neg_of_pos_of_neg (Real.exp_pos _) (neg_of_mul_neg_right he (hy t).le)

private theorem stopped {t : ℝ} (he : frame.y (c.field.eval (L.z t)) = 0) :
    scaled L t = 0 := by
  rw [height,velocity] at he
  rw [scaled,(mul_eq_zero.mp he).resolve_left (y_ne_zero L t),mul_zero]

private theorem straddle (hy : ∀ t, 0 < y L t) {M : ℝ} (hb : c.B < 0)
    (hd : ∀ z, c.damping z = c.B*(z-M)) : M < y L s.b := by
  by_contra! hu
  obtain ⟨f,hp,df⟩ := periodic_energy L
  have hm : Monotone f := by
    apply monotone_of_deriv_nonneg (fun t => (df t).differentiableAt)
    intro t
    have hz : y L t ≤ y L s.b := by simpa only [height] using s.hi t
    rw [(df t).deriv,hd]
    exact mul_nonneg (mul_nonneg_of_nonpos_of_nonpos hb.le (sub_nonpos.mpr (hz.trans hu)))
      (sq_nonneg _)
  obtain ⟨r,hr,he⟩ := hp.exists_mem_Ioc L.pos s.b s.a
  have hle : f s.b ≤ f s.a := by
    rw [he]
    exact (hm hr.2).trans_eq (hp s.a)
  have hv : StrictMonoOn f (Icc s.a s.b) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc _ _)
      (fun t _ => (df t).continuousAt.continuousWithinAt)
    rw [interior_Icc]
    intro t ht
    have hz : y L t < y L s.b := by
      simpa only [height] using s.mono (Ioo_subset_Icc_self ht) ⟨s.ab.le,le_rfl⟩ ht.2
    rw [(df t).deriv,hd]
    exact mul_pos (mul_pos_of_neg_of_neg hb (sub_neg.mpr (hz.trans_le hu)))
      (sq_pos_of_pos (up L s hy ht))
  exact (hv ⟨le_rfl,s.ab.le⟩ ⟨s.ab.le,le_rfl⟩ s.ab).not_ge hle

private theorem traversal (hy : ∀ t, 0 < y L t)
    (a : Data c) (hlm : y L s.a < a.M) (hmn : a.M < y L s.b)
    (hR : ∀ t ∈ Ioc a.M (y L s.b), c.R t < 0) :
    (∫ t in s.a..s.c, c.field.trace (L.z t)) < 0 := by
  let l := y L s.a
  let n := y L s.b
  have hcl : y L s.c = l := congrArg Prod.snd s.closed
  have ha : StrictMonoOn (y L) (Icc s.a s.b) := by simpa only [height] using s.mono
  have hb : StrictAntiOn (y L) (Icc s.b s.c) := by simpa only [height] using s.anti
  obtain ⟨i⟩ : Nonempty (Pullback (y L) s.a s.b l n) :=
    Pullback.of_mono s.ab.le L.continuous.snd.continuousOn ha rfl rfl
  obtain ⟨j⟩ : Nonempty (Pullback (y L) s.b s.c l n) :=
    Pullback.of_anti s.bc.le L.continuous.snd.continuousOn hb rfl hcl
  have hil : i.x l = s.a := i.left _ ⟨le_rfl,s.ab.le⟩
  have hin : i.x n = s.b := i.left _ ⟨s.ab.le,le_rfl⟩
  have hjl : j.x l = s.c :=
    (congrArg j.x hcl.symm).trans (j.left _ ⟨s.bc.le,le_rfl⟩)
  have hjn : j.x n = s.b := j.left _ ⟨le_rfl,s.bc.le⟩
  have va := stopped L s.bottom
  have vb := stopped L s.top
  have vc : scaled L s.c = 0 := by simpa only [scaled,u,v,y,s.closed] using va
  obtain ⟨w,hw⟩ := a.arc L (σ:=1) (hy s.a) i (by norm_num)
    (fun t ht => mul_pos zero_lt_one (up L s hy ht)) (by rw [hil,va]) (by rw [hin,vb])
  obtain ⟨r,hr⟩ := a.arc L (σ:= -1) (hy s.a) j (by norm_num)
    (fun t ht => mul_pos_of_neg_of_neg (by norm_num) (down L s hy ht))
    (by rw [hjl,vc]) (by rw [hjn,vb])
  have h := a.paired L w r s.a (hy s.a) ⟨hlm,hmn⟩ hR
  change Data.clock L s.a (r.T l)-Data.clock L s.a (w.T l) <
    Data.clock L s.a (r.T n)-Data.clock L s.a (w.T n) at h
  simp only [hw,hr,hil,hin,hjl,hjn,Data.clock,u,y,s.closed,intervalIntegral.integral_same] at h
  linarith only [h]

/-- One orbit surrounding a positive-trace upper equilibrium attracts
strictly in this chart, even with an invariant affine line. -/
theorem strong_source (hg : c.g = 0) (hb : c.B < 0) (hq : 0 < c.q) (hk : c.q < 1)
    {G : Orbit} {m : Plane} {P : ℝ → ℝ} {r : ℝ}
    (hy : 0 < m.2) (ht : 0 < c.field.trace m) (he : c.field.eval m = 0)
    (hG : Surrounds G m) (hr : ReturnAt c.field G P r) : deriv P r < 1 := by
  obtain ⟨T,hT,w,hw,hp,hw',hno,hM⟩ := hr.multiplier
  let L : Loop c.field := ⟨w,hw,⟨T/2,0,hno _ ⟨by linarith,by linarith⟩⟩,T,hT,hp⟩
  have hmc : Surrounds (range L.z) m := hw'.symm ▸ hG
  obtain ⟨s⟩ := frame.nonempty_span L c.hor_T
  obtain ⟨⟨u,hu⟩,⟨v,hv⟩⟩ := frame.surrounds_level hmc
  simp only [height] at hu hv
  have hh : ∀ t, 0 < y L t := by
    rcases half_plane L with ha|ha
    · exact ha
    exact ((hy.trans hv).not_gt (ha v)).elim
  let M := c.d/(-c.B)
  have hd : c.d = -c.B*M := (mul_div_cancel₀ _ (neg_ne_zero.mpr hb.ne)).symm
  have hD (z : ℝ) : c.damping z = c.B*(z-M) := by
    simp only [damping,hg,hd,mul_zero,zero_div,sub_zero]
    ring
  have hx : m.1 = 0 := by
    have hv' := congrArg Prod.snd he
    have hh' : m.1*m.2 = 0 := by simpa [Perko.Chart.field,Field.eval,Poly.eval,hg] using hv'
    exact (mul_eq_zero.mp hh').resolve_right hy.ne'
  have htm : 0 < c.B*(m.2-M) := by
    dsimp [Field.trace,Poly.dx,Poly.dy,Perko.Chart.field] at ht
    rw [hx,hd] at ht
    linarith only [ht]
  have hml := sub_neg.mp (neg_of_mul_pos_right htm hb.le)
  have hlm : y L s.a < M := by
    have ha := s.lo u
    simp only [height] at ha
    exact (ha.trans_lt hu).trans hml
  have hmn := straddle L s hh hb hD
  have hR := (restoring_signs L hh s m hmc he).2
  let a : Data c := ⟨hg,hb,hq,hk,M,hy.trans hml,hd,hR _ ⟨hml,hmn.le⟩⟩
  have hd' := traversal L s hh a hlm hmn (fun z hz => hR z ⟨hml.trans hz.1,hz.2⟩)
  rw [span_integral_eq s hno] at hd'
  rw [hM,←Real.exp_zero,Real.exp_lt_exp]
  exact hd'

end
end ChamberLine
