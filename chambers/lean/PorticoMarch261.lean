import PorticoFit261
open Set Filter Function
open scoped Topology ContDiff
noncomputable section
namespace Chambers.Portico
open Chambers.Affine Wheel
variable {f g:Coeff} {p q v w:Plane} {K:Set Plane} {x y t:ℝ}
namespace Hill
open Data (heat score a b c d model pose Tower H P R)
variable {A B W s r l:ℝ} {u z:Data}
variable {G:Data→ℝ}
def LiftBy (z:Data) (P:Data→Prop):=∀ᶠw:Data×ℝ in 𝓝 (wind z,0),0<w.2→P (z+w.2 • w.1)
def T (z:Data):ℝ→Data:=fun t=>z+t • wind z
lemma T0:T z 0=z:=by simp [T]
lemma DT:HasDerivAt (T z) (wind z) 0:=by
  have hi:=((hasDerivAt_id' (0:ℝ)).smul_const (wind z)).const_add z
  rw [one_smul] at hi;exact hi
lemma heatD:HasDerivAt (fun t=>heat (T z t)) (speedW (wind z)) 0:=by
  simp_rw [Data.heat_eq]
  have hb:HasDerivAt (fun t=>b (T z t)) (b (wind z)) 0:=(DT (z:=z)).fst.snd
  have hd:HasDerivAt (fun t=>d (T z t)) (d (wind z)) 0:=(DT (z:=z)).snd.snd
  exact ((hb.sub_const 1).div_const 2).fun_sub hd
lemma rise (hc:ContDiffAt ℝ 1 G z) (hd:HasDerivAt (fun t=>G (T z t)) x 0) (hx:0<x):
    LiftBy z fun v=>G z<G v:=by
  let L:=fun w:Data×ℝ=>z+w.2 • w.1
  have he:ContDiff ℝ 1 L:=by unfold L;fun_prop
  have hg:L (wind z,0)=z:=T0
  have hi:ContDiffAt ℝ 1 (G ∘ L) (wind z,0):=(hg.symm ▸ hc).comp _ he.contDiffAt
  have hh:0<deriv (fun t=>(G ∘ L) (wind z,t)) 0:=hd.deriv.symm ▸ hx
  filter_upwards [Local.advance hi hh] with w hw ht
  simpa only [comp_apply,L,zero_smul,add_zero] using hw ht
lemma grow (hc:ContDiffAt ℝ 1 G z) (hd:HasDerivAt (fun t=>G (T z t)) x 0)
    (hx:G z*l*speedW (wind z)<x):
    LiftBy z fun v=>G z*Real.exp (l*(heat v-heat z))<G v:=by
  let M:=fun v:Data=>G v-G z*Real.exp (l*(heat v-heat z))
  have he:ContDiffAt ℝ 1 M z:=by
    have hv:=smooth_heat.contDiffAt (x:=z);unfold M;fun_prop
  have hg:HasDerivAt (fun s=>M (T z s)) (x-G z*l*speedW (wind z)) 0:=by
    apply (hd.fun_sub (((((heatD (z:=z)).sub_const (heat z)).const_mul l).exp).const_mul (G z))).congr_deriv
    simp [T0];ring
  filter_upwards [rise he hg (sub_pos.mpr hx)] with w hw ht
  have hv:=hw ht
  simp only [M,sub_self,mul_zero,Real.exp_zero,mul_one] at hv
  exact sub_pos.mp hv
lemma ramp (hc:ContDiffAt ℝ 1 G z) (hd:HasDerivAt (fun t=>G (T z t)) x 0)
    (hx:l*speedW (wind z)<x):
    LiftBy z fun v=>l*(heat v-heat z)<G v-G z:=by
  let M:=fun v:Data=>G v-l*heat v
  have he:ContDiffAt ℝ 1 M z:=hc.sub (contDiffAt_const.mul smooth_heat.contDiffAt)
  have hg:HasDerivAt (fun s=>M (T z s)) (x-l*speedW (wind z)) 0:=hd.fun_sub ((heatD (z:=z)).const_mul l)
  filter_upwards [rise he hg (sub_pos.mpr hx)] with w hw ht
  have hv:=hw ht;unfold M at hv;linarith only [hv]
lemma combine_exp (h₁:x*Real.exp (l*(A-B))≤y) (h₂:y*Real.exp (l*(W-A))≤r):x*Real.exp (l*(W-B))≤r:=by
  rw [show l*(W-B)=l*(A-B)+l*(W-A) by ring,Real.exp_add,←mul_assoc]
  exact (mul_le_mul_of_nonneg_right h₁ (Real.exp_pos _).le).trans h₂
lemma climb_box (h:Tower u) (k:Local.Quill z) (hb:z∈box u):
    LiftBy z fun v=>score v=0→v∈box u ∧ heat v<heat z:=by
  obtain ⟨hv,ha,hc,hd⟩:=fit h k hb.2.1.2
  have eq':HasDerivAt (fun t=>a (T z t)) (a z*climb z) 0:=by rw [←rising k.1];exact (DT (z:=z)).fst.fst
  have eq'':HasDerivAt (fun t=>b (T z t)) (b (wind z)) 0:=(DT (z:=z)).fst.snd
  have ae:ContDiffAt ℝ 1 a z:=by unfold a;fun_prop
  have be:ContDiffAt ℝ 1 b z:=by unfold b;fun_prop
  obtain ⟨ha,ha'⟩:=abs_lt.mp ha;obtain ⟨hc,hc'⟩:=abs_lt.mp hc
  have h₀:=rise smooth_heat.contDiffAt.neg (heatD (z:=z)).neg (neg_pos.mpr hv)
  have h₁:=grow (l:=level u) ae eq' (by linarith only [mul_lt_mul_of_pos_left ha k.1.up])
  have h₂:=grow (l:= -level u) ae.neg eq'.neg (by linarith only [mul_lt_mul_of_pos_left ha' k.1.up])
  have h₃:=ramp (l:=level u) be eq'' (by linarith only [hc])
  have h₄:=ramp (l:=level u) be.neg eq''.neg (by linarith only [hc'])
  have hip:0<border z:=(region k.1.up k.1.flat k.1.high).mp k.1.base
  have h₅:=grow (l:=level u) (smooth_border k.1.up) (D_border k.1) (by linarith only [mul_lt_mul_of_pos_left hd hip])
  have ht:Continuous (fun w:Data×ℝ=>z+w.2 • w.1):=by fun_prop
  have hr:Tendsto (fun w:Data×ℝ=>z+w.2 • w.1) (𝓝 (wind z,0)) (𝓝 z):=by simpa using ht.tendsto (wind z,0)
  filter_upwards [h₀,h₁,h₂,h₃,h₄,h₅,hr.eventually (smooth_heat.continuous.continuousAt.eventually_const_lt k.2)] with w h₀ h₁ h₂ h₃ h₄ h₅ hm ht hf
  let v:=z+w.2 • w.1
  have hi:heat v<heat z:=neg_lt_neg_iff.mp (h₀ ht)
  refine ⟨⟨hf,⟨hm.le,hi.le.trans hb.2.1.2⟩,combine_exp hb.2.2.1 (h₁ ht).le,?_,?_,combine_exp hb.2.2.2.2.2 (h₅ ht).le⟩,hi⟩
  · have hw:=h₂ ht
    change -a z*Real.exp (-level u*(heat v-heat z))< -a v at hw
    have hh: -a u*Real.exp (-level u*(heat z-heat u))≤ -a z:=by
      rw [show -level u*(heat z-heat u)=level u*(heat u-heat z) by ring,neg_mul,neg_le_neg_iff]
      exact hb.2.2.2.1
    have hx:=combine_exp hh hw.le
    rw [show -level u*(heat v-heat u)=level u*(heat u-heat v) by ring,neg_mul,neg_le_neg_iff] at hx
    exact hx
  have hx:=h₃ ht;have hy:=h₄ ht
  have hp:=abs_le.mp hb.2.2.2.2.1
  rw [abs_le];constructor <;>linarith only [hx,hy,hp.1,hp.2]
end Hill
end Chambers.Portico
