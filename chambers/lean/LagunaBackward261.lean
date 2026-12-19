import LagunaCrust261
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Sct.Inlet
open Chambers.Affine Wheel
variable {f g k : Coeff} {K H G : Set Plane} {p : Plane} {s t x y : ℝ}
namespace Lagoon.Bar
variable {a j:ℝ} {X:Bar}
structure Cold (u v t:ℝ):Prop where
  a:3<u
  s:t≤0
  start:0<v+t
  short:t^2<1/2
namespace Cold
variable (h:Cold a j s)
include h
theorem pos:0<a:=by linarith only [h.a]
theorem slope_pos:0<j:=by linarith only [h.start,h.s]
theorem w:0<1-j*s:=by linarith only [mul_nonpos_of_nonneg_of_nonpos h.slope_pos.le h.s]
theorem sub (ht:t∈Icc s 0):Cold a j t:=⟨h.a,ht.2,by linarith only [ht.1,h.start],by
  linarith only [mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr ht.1) (add_nonpos ht.2 h.s),h.short]⟩
theorem floor:0<deck a j s:=by unfold deck;have ha:=h.pos;have hw:=h.w;positivity
theorem little:1+s^2≤1-j*s:=by linarith only [mul_nonpos_of_nonneg_of_nonpos h.start.le h.s]
theorem room:deck a j s+s^2<1:=by
  have he:deck a j s≤1/a:=by
    rw [deck,div_le_div_iff₀ (mul_pos h.pos (sq_pos_of_pos h.w)) h.pos]
    linarith only [mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) h.little 2) h.pos.le]
  linarith only [he,one_div_lt_one_div_of_lt (by norm_num: (0:ℝ)<3) h.a,h.short]
theorem area:deck a j s<1+tilt j s*s:=by
  have ht:0<1+s^2:=by positivity
  have hv:1+tilt j s*s=(1+s^2)/(1-j*s):=by unfold tilt;field_simp [h.w.ne'];ring
  have hu:1+s^2<a*(1-j*s):=h.little.trans_lt (by linarith only [mul_lt_mul_of_pos_right h.a h.w,h.w])
  rw [hv,deck,div_lt_div_iff₀ (mul_pos h.pos (sq_pos_of_pos h.w)) h.w]
  linarith only [mul_lt_mul_of_pos_right hu (mul_pos ht h.w)]
theorem frost:(rail a j s).white:=by
  have hz:=div_pos h.start h.w
  refine ⟨⟨h.floor,?_,hz,?_,?_⟩,?_⟩
  · change deck a j s<1;nlinarith only [h.room,sq_nonneg s]
  · change s*s<1-deck a j s;linarith only [h.room]
  · exact (mul_nonpos_of_nonneg_of_nonpos hz.le h.s).trans_lt (add_pos_of_pos_of_nonneg h.floor (mul_self_nonneg s))
  change -tilt j s*s<1-deck a j s;linarith only [h.area]
theorem form:(rail a j s).base=tag a j (drift a j s):=line h.pos.ne' h.w.ne'
theorem smooth:DifferentiableAt ℝ (rail a j) s:=by
  have he:=h.w.ne';have hv:=mul_ne_zero h.pos.ne' (pow_ne_zero 2 he)
  unfold rail tilt deck;fun_prop
theorem falls:rate a j s<0:=by
  have hh:=h.w
  have he:1<(1-s^2)/deck a j s:=(one_lt_div h.floor).mpr (by linarith only [h.room])
  exact mul_neg_of_pos_of_neg (by positivity) (sub_neg.mpr he)
theorem flux:HasDerivAt (drift a j) (rate a j s) s:=by
  have h₁:=hasDerivAt_id' s
  have h₂:HasDerivAt (fun x:ℝ=>1-j*x) (-j) s:=by simpa using (h₁.const_mul j).const_sub 1
  have hh:=((h₁.const_add j).div h₂ h.w.ne').add
    ((((h₁.const_sub j).const_mul a).mul h₂).div ((h₁.pow 2).const_add 1) (show 1+s^2≠0 by positivity))
  convert hh using 1 <;>try rfl
  unfold rate deck
  simp only [Pi.mul_apply,Pi.pow_apply]
  field_simp [h.pos.ne',h.w.ne'];ring
theorem lowering:StrictAntiOn (drift a j) (Icc s 0):=by
  apply strictAntiOn_of_deriv_neg (convex_Icc _ _) (fun t ht=>(h.sub ht).flux.continuousAt.continuousWithinAt)
  intro t ht
  have hh:=h.sub (interior_subset ht)
  rw [hh.flux.deriv];exact hh.falls
theorem range (hs:s<0):length a j (drift a j s)<0:=by
  have hv:=h.lowering (left_mem_Icc.mpr hs.le) (right_mem_Icc.mpr hs.le) hs
  rw [show drift a j 0=(1+a)*j by simp [drift,tilt];ring] at hv
  exact sub_neg.mpr hv
theorem merit (hs:(rail a j s).base.first<0) (ht:t∈Icc s 0):(rail a j t).base.first<0:=by
  have hh:=h.lowering.antitoneOn (left_mem_Icc.mpr h.s) ht ht.1
  rw [h.form,sign_tag] at hs
  rw [(h.sub ht).form,sign_tag]
  have ha:=h.pos
  unfold length at hs ⊢
  linarith only [hs,mul_le_mul_of_nonneg_left hh (show 0≤a*(1+3*j^2) by positivity)]
theorem press (hs:s<0) (hf:(rail a j s).base.first<0):Pressure (rail a j s).base (Hold.E 0):=by
  rw [h.form] at hf ⊢
  have hm:=h.range hs
  have hc:j*length a j (drift a j s)<1+j^2:=(mul_neg_of_pos_of_neg h.slope_pos hm).trans (by positivity)
  have hd:0<drift a j s:=lt_trans (mul_pos (by linarith only [h.a]) h.slope_pos) (sub_neg.mp hm)
  have hr:0<leadResultant (tag a j (drift a j s)).W:=by rw [res_tag];exact mul_pos h.pos (sq_pos_of_neg hm)
  exact (show Hold.Air (tag a j (drift a j s)) from ⟨hr,hf,h.pos,hd,parted_tag h.pos hc⟩).sector_capture (pass_tag h.pos)
end Cold
theorem polar {X:Bar} (h:X.white) (hp:X.m<0) (hm:X.m=X.n) (hs:X.m^2<1/2) (hd:X.base.first<0):
    ∃a j,Cold a j X.m ∧ X=rail a j X.m:=by
  let a:=(1+X.z*X.m)^2/X.r
  let j:=(X.z-X.m)/(1+X.z*X.m)
  have hr:=h.1.r;have hz:=h.1.z;have he:=h.2
  rw [←hm] at he
  have hw:0<1+X.z*X.m:=by linarith only [hr,he]
  have ha:0<a:=div_pos (sq_pos_of_pos hw) hr
  have hj:0<j:=div_pos (sub_pos.mpr (hp.trans hz)) hw
  have hi:1-j*X.m=(1+X.m^2)/(1+X.z*X.m):=by unfold j;field_simp;ring
  have hg:0<1-j*X.m:=by rw [hi];positivity
  have hk:tilt j X.m=X.z:=by unfold tilt;rw [hi];unfold j;field_simp;ring
  have hi':deck a j X.m=X.r:=by unfold deck;rw [hi];unfold a;field_simp [show 1+X.m*X.z≠0 by rw [mul_comm];exact hw.ne']
  have hf:X=rail a j X.m:=by unfold rail;rw [hi',hk];exact Prod.ext rfl (Prod.ext rfl hm.symm)
  have hu:X.base=tag a j (drift a j X.m):=(congrArg base hf).trans (line ha.ne' hg.ne')
  have hn:X.D=drift a j X.m:=congrArg Base.d hu
  have hl:length a j X.D<0:=by
    have h₀:length a j X.D=X.m*(1+X.z^2)*(1+X.z*X.m-X.r)/(X.r*(1+X.z*X.m)):=by
      unfold length a j D M;rw [←hm];field_simp;ring
    rw [h₀]
    exact div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos hp (by positivity))
      (by linarith only [he])) (mul_pos hr hw)
  have h₁:3<a:=by
    rw [hu,sign_tag,←hn] at hd
    by_contra! e
    have h₂:0≤a*j*(3-a)*(1+j^2):=by have:=sub_nonneg.mpr e;positivity
    linarith only [hd,h₂,mul_neg_of_pos_of_neg (show 0<a*(1+3*j^2) by positivity) hl]
  have h₂:0<j+X.m:=(div_pos_iff_of_pos_right hg).mp (hz.trans_eq hk.symm)
  exact ⟨a,j,⟨h₁,hp.le,h₂,hs⟩,hf⟩
end Lagoon.Bar
end Chambers.Sct.Inlet
