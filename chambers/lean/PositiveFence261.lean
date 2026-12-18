import FenceBounds261
import FenceCircuit261
import FenceLoop261

/-! For a positive leading pair with one direction, a sufficiently
    steep hyperbolic arc gives the required confinement. -/
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Fence
open Chambers.Offset (Raw)
variable {p : Raw} {m : Plane}

structure Oval (p : Raw) : Prop where
  lo : 0<p.q
  hi : p.q<1
  gap : p.B^2+4*(1-p.q)*p.C<0
  offset : 0<p.g

namespace Oval
variable (h : Oval p)
include h

theorem positive (t : ℝ) : 0<lead p t := by
  by_contra! ht
  have he := mul_nonpos_of_nonneg_of_nonpos (sub_pos.mpr h.hi).le ht
  unfold lead at he
  linarith only [he,h.gap,sq_nonneg (2*(1-p.q)*t-p.B)]

theorem cp : p.C<0 := by simpa [lead] using h.positive 0

theorem pole (x y : ℝ) (hy : 0<y) : ang p.make (x,y)≠0 := by
  have he : ang p.make (x,y) = y^3*lead p (x/y) := by
    simp [ang,hom,Raw.make,lead];field_simp;ring
  rw [he]
  exact (mul_pos (pow_pos hy 3) (h.positive _)).ne'

omit h in
theorem negative {r : Data} (ha : r.A<0) (hd : r.B^2<4*r.A*r.C)
    (y w : ℝ) (hy : y≠0) : r.form y w<0 := by
  unfold Data.form
  rcases eq_or_ne w 0 with rfl|hw
  · simpa using mul_neg_of_neg_of_pos ha (sq_pos_of_ne_zero hy)
  by_contra! he
  linarith only [mul_nonpos_of_nonpos_of_nonneg ha.le he,
    mul_lt_mul_of_pos_right hd (sq_pos_of_ne_zero hw),sq_nonneg (2*r.A*y+r.B*w)]

theorem ready (hm : 0<m.2) :
    ∃ r : Data, r.p=p ∧ r.Ready ∧ 0<r.b ∧ r.V m (0,1)<0 := by
  let l := -p.d/(1+2*p.q)
  let c := p.g/4
  have hp : 0<1+2*p.q := by linarith only [h.lo]
  have hc : 0<c := div_pos h.offset (by norm_num)
  let r := fun t : ℝ => (⟨p,1/t,l,c⟩ : Data)
  let A := fun t : ℝ => p.C*t^2+p.B*t+(p.q-1)
  let B := fun t : ℝ => (p.e+p.B*l)*t+(p.q-1)*l+p.d+p.q*l
  let C := fun t : ℝ => (p.j+p.d*l+p.q*l^2-p.B*c)*t - p.g-2*p.q*c
  let E := fun t : ℝ => ((m.1-l)*m.2+c)*t-m.2^2
  have ha : A 0<0 := by simpa [A] using sub_neg.mpr h.hi
  have hc' : C 0<0 := by simp only [C,mul_zero,zero_sub];linarith only [h.offset,mul_pos h.lo hc]
  have hd : 0*(B 0)^2 < 4*A 0*C 0 := by linarith only [mul_pos_of_neg_of_neg ha hc']
  have he : E 0<0 := by simp [E,sq_pos_of_pos hm]
  have ca : Continuous A := by unfold A;fun_prop
  have cb : Continuous (fun t => t*(B t)^2) := by unfold B;fun_prop
  have cc : Continuous (fun t => 4*A t*C t) := by unfold A C;fun_prop
  have ce : Continuous E := by unfold E;fun_prop
  have ex : ∀ᶠ t in 𝓝[>] (0:ℝ), 0<t ∧ A t<0 ∧ t*(B t)^2 < 4*A t*C t ∧ E t<0 := by
    filter_upwards [self_mem_nhdsWithin,nhdsWithin_le_nhds (ca.continuousAt.eventually_lt continuousAt_const ha),
      nhdsWithin_le_nhds (cb.continuousAt.eventually_lt cc.continuousAt hd),
      nhdsWithin_le_nhds (ce.continuousAt.eventually_lt continuousAt_const he)] with t ht ha hd he
    exact ⟨ht,ha,hd,he⟩
  obtain ⟨t,ht,ha,hd,he⟩ := ex.exists
  have ha' : A t=(r t).A*t^2 := by unfold A Data.A Data.D r;dsimp;field_simp;ring
  have hb' : B t=(r t).B*t := by unfold B Data.B Data.D r;dsimp;field_simp;ring
  have hc'' : C t=(r t).C*t := by unfold C Data.C r;dsimp;field_simp;ring
  have he' : E t=(r t).V m (0,1)*t := by
    simp [E,Data.V,Data.rail,Single.X,Single.Y,r];field_simp;ring
  rw [ha'] at ha
  rw [he'] at he
  rw [ha',hb',hc''] at hd
  have hdisc : (r t).B^2<4*(r t).A*(r t).C := by
    apply lt_of_mul_lt_mul_right _ (pow_pos ht 3).le
    linarith only [hd]
  refine ⟨r t,rfl,⟨h.lo,h.hi,h.offset,hc,?_,?_,negative
    (neg_of_mul_neg_left ha (sq_nonneg _)) hdisc,fun x y hy _ => h.pole x y hy⟩,
    one_div_pos.mpr ht,neg_of_mul_neg_left he ht.le⟩
  · change 0<p.g-(1+p.q)*c
    have he : 4*c=p.g := by unfold c;ring
    linarith only [he,hc,mul_lt_mul_of_pos_right h.hi hc]
  change p.d+(1+2*p.q)*l=0
  unfold l;rw [mul_div_cancel₀ _ hp.ne',add_neg_cancel]

theorem free (hz : ∀ m, vel p.make m=0 → 0<det p.make m) : ¬circuit p.make := by
  obtain ⟨r,rfl,hr,hb,_⟩ := h.ready (m:=(0,1)) zero_lt_one
  exact no_circuit hr hb hz

end Oval
end Chambers.Fence
