import StrandPaired261

/-! The ratio of outgoing to incoming
    offsets diverges near an expanding
    saddle. No linearization is assumed. -/
open Set Filter Function
open scoped Topology ContDiff
noncomputable section
namespace Chambers.Strand
open Chambers.Affine
namespace Fan
open March (Strip go)
variable {u v:Site} {x:Plane} {κ N y:ℝ} (b:Fan u)
variable {l:ℝ}
def os (κ N:ℝ) (v:Site) (l:ℝ) (x:Plane):=(b.send κ N v l).shore v.1 x
def is' (κ N:ℝ) (v:Site) (l:ℝ) (x:Plane):=(b.pull κ N v l).shore (-v.1) x
def outD (κ N:ℝ) (v:Site) (l:ℝ) (x:Plane):=b.d (v,b.os κ N v l x)
def inD (κ N:ℝ) (v:Site) (l:ℝ) (x:Plane):=b.e (v,b.is' κ N v l x)
def W (v:Site) (l:ℝ):=b.right (v,l)-b.left (v,l)
theorem de (he:x.2=l):b.d (v,x)+b.e (v,x)=b.W v l:=by
  unfold d e W;dsimp only;rw [he];ring

variable {b}
namespace Band
variable (h:b.Band κ N v l) (hx:x∈b.slot v l)
include h hx
theorem op:(b.send κ N v l).Pass v.1 x:=h.forward.pass (b.sends hx)
theorem ip:(b.pull κ N v l).Pass (-v.1) x:=h.backward.pass (b.pulls hx)
theorem out_range:0<b.outD κ N v l x ∧ b.outD κ N v l x≤b.d (v,x):=⟨(h.op hx).left,(h.op hx).tight⟩
theorem in_range:0<b.inD κ N v l x ∧ b.inD κ N v l x≤b.e (v,x):=⟨(h.ip hx).left,(h.ip hx).tight⟩
theorem outer_gain:
    Real.exp (κ*(b.send κ N v l).stop v.1 x)*(b.d (v,x)*b.e (v,x))≤b.outD κ N v l x*b.W v l:=by
  have hp:=h.op hx
  have hg:=((h.forward.left hp.all).product (h.forward.right hp.all)).minor (L:=κ) hp.pos.le
    (fun t ht=>(h.ranges (hp.all t ht).1 (hp.all t ht).2.1 (hp.all t ht).2.2).2.1)
    (fun t ht=>mul_nonneg (hp.all t ht).2.1 (hp.all t ht).2.2)
  simp only [Pi.mul_apply,comp_apply,March.zero] at hg
  apply hg.trans
  refine mul_le_mul_of_nonneg_left ?_ hp.left.le
  change b.e (v,b.os κ N v l x)≤b.W v l
  rw [←b.de (l:=l) (v:=v) (x:=b.os κ N v l x) hp.level]
  exact le_add_of_nonneg_left hp.left.le
theorem inner_loss:
    b.inD κ N v l x*(b.W v l-b.inD κ N v l x)≤b.d (v,x)*b.e (v,x):=by
  have hp:=h.ip hx
  have hh (t) (ht:t∈Icc 0 ((b.pull κ N v l).stop (-v.1) x)):
      -b.g (v,go (-v.1) x t)+ -b.a (v,go (-v.1) x t)≤0:=by
    have hk:=hp.all t ht
    have hd:=(h.ranges hk.1 hk.2.2 hk.2.1).2.1
    linarith only [hd,h.pos]
  have hg:=((h.backward.left hp.all).product (h.backward.right hp.all)).down hp.pos.le hh
    (fun t ht=>mul_nonneg (hp.all t ht).2.1 (hp.all t ht).2.2)
  simp only [Pi.mul_apply,comp_apply,March.zero] at hg
  rw [←b.de (l:=l) (v:=v) (x:=b.is' κ N v l x) hp.level,inD,add_sub_cancel_right,mul_comm (b.d (v,x))]
  exact hg

theorem compare {M:ℝ} (ht:2*M/κ≤(b.send κ N v l).stop v.1 x) (he:2*b.e (v,x)≤b.W v l):
    M*b.inD κ N v l x<b.outD κ N v l x:=by
  have hT:2*M<Real.exp (κ*(b.send κ N v l).stop v.1 x):=by
    linarith only [(div_le_iff₀ h.pos).mp ht,Real.add_one_le_exp (κ*(b.send κ N v l).stop v.1 x)]
  have hin:=h.in_range hx
  have ho:b.W v l/2≤b.W v l-b.inD κ N v l x:=by linarith only [he,hin.2]
  have hw:0<b.W v l:=sub_pos.mpr ((h.all l (left_mem_Icc.mpr h.high.le)).apart h.high)
  have hv:0<b.inD κ N v l x*(b.W v l/2):=mul_pos hin.1 (half_pos hw)
  have hh:=(mul_le_mul_of_nonneg_left ho hin.1.le).trans (h.inner_loss hx)
  have hj:=(mul_lt_mul_of_pos_right hT hv).trans_le
    ((mul_le_mul_of_nonneg_left hh (Real.exp_pos _).le).trans (h.outer_gain hx))
  apply (mul_lt_mul_iff_left₀ hw).mp
  linarith only [hj]

end Band
end Fan
end Chambers.Strand