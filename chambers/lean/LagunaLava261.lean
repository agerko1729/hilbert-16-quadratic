import LagunaMagma261
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Sct.Inlet
open Chambers.Affine Wheel
variable {f g k : Coeff} {K H G : Set Plane} {p : Plane} {s t x y : ℝ}
namespace Lagoon.Bar
variable {X:Bar}
def fire (X:Bar) (f:Coeff):=X.proper ∧ X.splitSh.Coal f
def lava (X:Bar) (f:Coeff):=∃ᶠ Y in 𝓝 X,Y.fire f
theorem closed_lava (f:Coeff):IsClosed {X:Bar|X.lava f}:=by
  have he:{X:Bar|X.lava f}=closure {X:Bar|X.fire f}:=by ext;exact mem_closure_iff_frequently.symm
  rw [he];exact isClosed_closure
def Twin (X:Bar):=X.white ∧ X.n=X.m ∧ X.m<0
theorem Twin.cs (h:X.Twin):ContinuousAt splitSh X:=by
  have hm:=mul_ne_zero h.1.1.z.ne' h.2.2.ne
  have hn:=mul_ne_zero h.1.1.z.ne' (h.2.1.trans_lt h.2.2).ne
  have hr:=sub_ne_zero.mpr h.1.1.low.ne'
  unfold splitSh q pole;fun_prop
theorem Twin.side (h:X.Twin):X.splitSh.Plateau:=by
  have hp:=sub_pos.mpr h.1.1.low
  have hm:=h.2.2
  have hn:=h.2.1.trans_lt hm
  have hz:=h.1.1.z
  have hq:X.q∈Ioo 0 1:=⟨div_pos (mul_pos_of_neg_of_neg hm hn) hp,(div_lt_one hp).mpr h.1.1.excess⟩
  have he:X.pole X.n<0:=by
    have hh:(1-X.r)/(X.z*X.n)< -1:=(div_lt_iff_of_neg (mul_neg_of_pos_of_neg hz hn)).mpr (by linarith only [h.1.2])
    unfold pole;linarith only [hh]
  exact ⟨hq, (congrArg X.pole h.2.1.symm).le,he,h.1.1.r,h.1.1.low⟩
theorem Twin.tilt (h:X.Twin):X.splitSh.helm.α=X.z:=by
  have hq:=h.side.ratio
  change X.splitSh.helm.α^2=(1-X.r)/(X.q*(X.pole X.m-1)*(X.pole X.n-1)) at hq
  have hp:=sub_pos.mpr h.1.1.low;have hm:=h.2.2;have hy:=h.2.1.trans_lt hm;have hz:=h.1.1.z
  simp only [q,M,pole,add_sub_cancel_left] at hq
  field_simp [hm.ne,hy.ne] at hq
  nlinarith only [hq,h.side.z,hz]
theorem Twin.field (h:X.Twin):X.base=X.splitSh.helm.model:=by
  have hp:=sub_pos.mpr h.1.1.low;have hm:=h.2.2;have hy:=h.2.1.trans_lt hm;have hz:=h.1.1.z;have hr:=h.1.1.r
  apply model h.side.live h.tilt rfl _ (div_mul_cancel₀ _ hp.ne')
  change X.splitSh.helm.α*((1+2*X.q)*X.r+X.splitSh.B)/X.r=X.D
  rw [h.tilt,D,h.side.coefs.1]
  change X.z*((1+2*X.q)*X.r+(1+X.q-X.q*(X.r+X.pole X.m+X.pole X.n)))/X.r=_
  unfold q M pole;field_simp [hm.ne,hy.ne];ring

theorem Twin.pool (h:X.Twin) (hf:X.lava f):X.splitSh.Pool f:=h.cs.tendsto.frequently (hf.mono fun _ h=>h.2)
theorem fire.data (h:X.fire f) (ho:(field f).cycles.encard=1) (hf:¬Sheet.Flue f):
    3*X.M≤1-X.r ∧ X.m+X.n≤ -2*X.z:=by
  have hs:0<X.splitSh.sign:=lt_of_not_ge (fun e=>hf (h.2.cold ho e))
  obtain ⟨hq,hb,_⟩:=h.1.side.good.demand hs h.2.2.2.trap
  change X.q<1/3 at hq
  have hp:=sub_pos.mpr h.1.1.1.low
  have hq':X.q*(1-X.r)=X.M:=div_mul_cancel₀ _ hp.ne'
  have hz:=h.1.1.1.z
  have hm:=h.1.2.2.ne
  have hn:=(h.1.2.1.trans h.1.2.2).ne
  have he:X.z*(X.splitSh.B-1+X.q*(1+X.r))= -(X.m+X.n):=by
    change X.z*((1+2*X.q-X.q*(1+X.pole X.m+X.pole X.n+X.r))-1+X.q*(1+X.r))=_
    unfold q M pole;field_simp;ring
  change 4-2*X.q≤X.splitSh.B at hb
  have hk:2≤X.splitSh.B-1+X.q*(1+X.r):=by
    have hu:0<X.q:=h.1.side.good.1.1
    linarith only [hb,hq,mul_pos hu h.1.1.1.r]
  exact ⟨by linarith only [hq',mul_lt_mul_of_pos_right hq hp],by linarith only [he,mul_le_mul_of_nonneg_left hk hz.le]⟩
theorem lava.data (h:X.lava f) (ho:(field f).cycles.encard=1) (hf:¬Sheet.Flue f):
    3*X.M≤1-X.r ∧ X.m+X.n≤ -2*X.z:=by
  have ht:IsClosed {X:Bar|3*X.M≤1-X.r ∧ X.m+X.n≤ -2*X.z}:=
    (isClosed_le (continuous_const.mul (cm.mul cn)) (continuous_const.sub cr)).inter
      (isClosed_le (cm.add cn) (continuous_const.mul cz))
  exact ht.mem_of_frequently_of_tendsto (h.mono fun _ h=>h.data ho hf) tendsto_id
theorem lava.twin (h:X.lava f) (ho:(field f).cycles.encard=1) (hf:¬Sheet.Flue f)
    (hz:0<X.z) (hr:0<X.r) (hn:X.n=X.m):X.Twin:=by
  obtain ⟨h₁,h₂⟩:=h.data ho hf
  unfold M at h₁
  rw [hn] at h₁ h₂
  have hm:X.m<0:=by linarith only [h₂,hz]
  have hu:=mul_pos_of_neg_of_neg hm hm
  have he:X.M=X.m*X.m:=by rw [M,hn]
  refine ⟨⟨⟨hr,by linarith only [h₁,hu],hz,by linarith only [h₁,he,hu],?_⟩,?_⟩,hn,hm⟩
  · linarith only [mul_neg_of_pos_of_neg hz hm,hr,he,hu]
  rw [hn]
  linarith only [mul_nonneg_of_nonpos_of_nonpos (show X.z+X.m≤0 by linarith only [h₂]) hm.le,h₁,hu]
end Lagoon.Bar
theorem Sheet.Plateau.lava {a:Sheet} (h:a.Plateau) (hf:a.Pool f):a.forge.lava f:=by
  refine h.ca.tendsto.frequently (hf.mono ?_)
  intro b hb
  exact ⟨hb.1.proper,(hb.1.good.plateau hb.1.split).restore.symm ▸ hb⟩
end Chambers.Sct.Inlet
