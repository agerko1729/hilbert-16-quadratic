import SkiesWaveProject261
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Skies.Median.Coast.Wave
open Chambers.Affine Trine Wheel
variable {p C D R s z u:ℝ} {x:Box} {q:Plane} {G K:Set Plane} {f:Coeff}
def mark (C:ℝ):Plane:=(-C,1/C)
def knot (C:ℝ) (x:Box):=mark (C+C*b x)
def rail (C B i:ℝ) (q:Plane):=q.1-C*B*i-C^2*(1+B)*(1+i)*q.2
structure Ridge (C:ℝ) (x:Box) (D:ℝ) (q:Plane):Prop where
  up:1<(1+D)*(1+C*q.2)
  low:0<rail C (b x) (-c x) q
  high:rail C (b x) (a x) q<0
theorem mast (hc:0<C) (i:ℝ) (q:Plane):
    Mast.edge (C+C*b x) (C+C*i) (q+mark C,1)=rail C (b x) i q:=by
  unfold Mast.edge mark rail;dsimp;field_simp;ring
theorem at_mark (p C:ℝ) (x:Box) (s:ℝ):(F p C x s).q=mark C:=Data.zenith _
theorem at_knot (p C:ℝ) (x:Box) (s:ℝ):(F p C x s).s=knot C x:=Data.seat _
def Orb (p C:ℝ) (x:Box) (s:ℝ) (G:Set Plane):=Binest.Circle (F p C x s).f (mark C) G
theorem on_rails (hc:0<C) (hx:Base p x) (hg:Orb p C x s G) (hq:q+mark C∈G):Ridge C x (b x) q:=by
  let w:=F p C x s
  have hw:=hx.ready hc s
  have hh:Binest.Circle w.f w.q G:=by rw [at_mark];exact hg
  have hu:=hw.middle_need hh hq
  have hl:0<(lo w).leg (q+mark C):=by simpa only [lo,one_mul] using (lo w).circle_sign hw hh hq
  have hv:(hi w).leg (q+mark C)<0:=by simpa only [hi,neg_one_mul,neg_pos] using (hi w).circle_sign hw hh hq
  change 0<Mast.edge (C+C*b x) (-(C*(c x-1))) (q+mark C,1) at hl
  change Mast.edge (C+C*b x) (C+C*a x) (q+mark C,1)<0 at hv
  rw [show -(C*(c x-1))=C+C*(-c x) by ring,mast hc] at hl
  rw [mast hc] at hv
  refine ⟨?_,hl,hv⟩
  change 1/(C+C*b x)<q.2+1/C at hu
  rw [div_lt_iff₀ (add_pos hc (mul_pos hc hx.gap))] at hu
  convert hu using 1;field_simp;ring
theorem mark_knot (hc:0<C) (hx:Base p x):xy C (b x) 0+mark C=knot C x:=by
  have hv:0<1+b x:=add_pos zero_lt_one hx.gap
  have hu:0<C+C*b x:=add_pos hc (mul_pos hc hx.gap)
  unfold xy knot mark;ext <;>dsimp <;>field_simp <;>ring
namespace Ridge
variable (h:Ridge C x D q)
include h
theorem positive (hd:0<D):0<1+C*q.2:=pos_of_mul_pos_right (zero_lt_one.trans h.up) (by linarith only [hd])
theorem within (hd:0<D):Z C q<D:=sub_lt_iff_lt_add.mpr
  ((div_lt_iff₀ (h.positive hd)).mpr (by rw [add_comm D];exact h.up))
theorem smaller (hd:0<D) {d:ℝ} (he:Z C q<d):Ridge C x d q:=
  ⟨(div_lt_iff₀ (h.positive hd)).mp (by rw [add_comm 1 d];exact sub_lt_iff_lt_add.mp he),h.low,h.high⟩
theorem frame (hc:0<C) (hd:0<D):
    -(b x-Z C q)*(c x+Z C q)<speed C q ∧ speed C q<(b x-Z C q)*(a x-Z C q):=by
  let z:=Z C q
  let u:=speed C q
  have hz:0<1+z:=xpos (h.positive hd)
  have hr (i:ℝ):rail C (b x) i q=(C/(1+z))*(u-(b x-z)*(i-z)):=by
    rw [←show xy C z u=q from decode hc (h.positive hd)]
    unfold rail xy;dsimp;field_simp;ring
  have hl:=h.low
  have hh:=h.high
  rw [hr] at hl hh
  have hv:=(div_pos hc hz).le
  exact ⟨by linarith only [pos_of_mul_pos_right hl hv],sub_neg.mp (neg_of_mul_neg_right hh hv)⟩
theorem small (hc:0<C) (hd:0<D) (hx:Base p x) (hf:D≤b x):
    |speed C q|≤(b x-Z C q)*(c x+b x+a x+1):=by
  obtain ⟨hl,hu⟩:=h.frame hc hd
  have hz:=(h.within hd).trans_le hf
  have h₁:=xpos (h.positive hd)
  have hp:=sub_nonneg.mpr hz.le
  refine abs_le.mpr ⟨?_,hu.le.trans (mul_le_mul_of_nonneg_left (by linarith only [h₁,hx.cp,hx.gap]) hp)⟩
  rw [neg_mul] at hl
  exact (neg_le_neg (mul_le_mul_of_nonneg_left (by linarith only [hz,hx.ap]) hp)).trans hl.le
end Ridge
end Chambers.Skies.Median.Coast.Wave